import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (p e : ℕ), p.Prime → 0 < e →
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K p],
    Fintype.card K = p ^ e →
    ∀ (n : ℕ), 0 < n →
      let weight : (Fin n → K × K) → ℕ := fun v =>
        (Finset.univ.filter (fun i => v i ≠ 0)).card
      let pairing : (Fin n → K × K) → (Fin n → K × K) → K := fun u v =>
        let s := Finset.sum (Finset.univ : Finset (Fin n)) fun i =>
          (u i).1 * (v i).2 - (v i).1 * (u i).2
        Finset.sum (Finset.univ : Finset (Fin e)) fun j => s ^ (p ^ (j : ℕ))
      let inDual : AddSubgroup (Fin n → K × K) → (Fin n → K × K) → Prop :=
        fun C v => ∀ u : C, pairing v u.val = 0
      let selfOrthogonal : AddSubgroup (Fin n → K × K) → Prop :=
        fun C => ∀ u : C, inDual C u.val
      let selfDual : AddSubgroup (Fin n → K × K) → Prop :=
        fun C => ∀ v : Fin n → K × K, v ∈ C ↔ inDual C v
      let distanceAboveTwo : AddSubgroup (Fin n → K × K) → Prop :=
        fun C => ∀ v : Fin n → K × K,
          inDual C v → v ≠ 0 → (v ∉ C ∨ selfDual C) → 2 < weight v
      ∀ (C D : AddSubgroup (Fin n → K × K)),
        selfOrthogonal C → selfOrthogonal D →
        distanceAboveTwo C → distanceAboveTwo D →
        ∀ f : C ≃+ D,
          (∀ u : C, weight (f u).val = weight u.val) →
          ∃ (π : Equiv.Perm (Fin n)) (τ : Fin n → Matrix (Fin 2) (Fin 2) K),
            (∀ i, (τ i).det = 1) ∧
            ∀ (u : C) (i : Fin n),
              let v := u.val (π.symm i)
              (f u).val i =
                (τ i 0 0 * v.1 + τ i 0 1 * v.2,
                 τ i 1 0 * v.1 + τ i 1 1 * v.2)
