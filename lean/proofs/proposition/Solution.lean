import Mathlib
import Target

private def tetraMem (u : Fin 4 → ZMod 3 × ZMod 3) : Prop :=
  (u 2).1 = (u 0).1 + (u 1).1 ∧
  (u 3).1 = (u 0).1 + 2 * (u 1).1 ∧
  (u 2).2 = (u 0).2 + (u 1).2 ∧
  (u 3).2 = (u 0).2 + 2 * (u 1).2

private def tetraCode : AddSubgroup (Fin 4 → ZMod 3 × ZMod 3) where
  carrier := {u | tetraMem u}
  zero_mem' := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp
  add_mem' := by
    intro a b ha hb
    rcases ha with ⟨ha1, ha2, ha3, ha4⟩
    rcases hb with ⟨hb1, hb2, hb3, hb4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (a 2).1 + (b 2).1 = (a 0).1 + (b 0).1 + ((a 1).1 + (b 1).1)
      rw [ha1, hb1]; ring
    · show (a 3).1 + (b 3).1 = (a 0).1 + (b 0).1 + 2 * ((a 1).1 + (b 1).1)
      rw [ha2, hb2]; ring
    · show (a 2).2 + (b 2).2 = (a 0).2 + (b 0).2 + ((a 1).2 + (b 1).2)
      rw [ha3, hb3]; ring
    · show (a 3).2 + (b 3).2 = (a 0).2 + (b 0).2 + 2 * ((a 1).2 + (b 1).2)
      rw [ha4, hb4]; ring
  neg_mem' := by
    intro a ha
    rcases ha with ⟨ha1, ha2, ha3, ha4⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · show -(a 2).1 = -(a 0).1 + -(a 1).1
      rw [ha1]; ring
    · show -(a 3).1 = -(a 0).1 + 2 * -(a 1).1
      rw [ha2]; ring
    · show -(a 2).2 = -(a 0).2 + -(a 1).2
      rw [ha3]; ring
    · show -(a 3).2 = -(a 0).2 + 2 * -(a 1).2
      rw [ha4]; ring

private def scaleMap (u : Fin 4 → ZMod 3 × ZMod 3) : Fin 4 → ZMod 3 × ZMod 3 :=
  fun i => ((u i).1, 2 * (u i).2)

private lemma scaleMap_mem {u : Fin 4 → ZMod 3 × ZMod 3} (hu : u ∈ tetraCode) :
    scaleMap u ∈ tetraCode := by
  rcases hu with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, ?_, ?_⟩
  · show 2 * (u 2).2 = 2 * (u 0).2 + 2 * (u 1).2
    rw [h3]; ring
  · show 2 * (u 3).2 = 2 * (u 0).2 + 2 * (2 * (u 1).2)
    rw [h4]; ring

private def scaleIso : tetraCode ≃+ tetraCode where
  toFun u := ⟨scaleMap u.val, scaleMap_mem u.property⟩
  invFun u := ⟨scaleMap u.val, scaleMap_mem u.property⟩
  left_inv u := by
    ext i
    · rfl
    · show 2 * (2 * (u.val i).2) = (u.val i).2
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination (u.val i).2 * h3
  right_inv u := by
    ext i
    · rfl
    · show 2 * (2 * (u.val i).2) = (u.val i).2
      have h3 : (3 : ZMod 3) = 0 := by decide
      linear_combination (u.val i).2 * h3
  map_add' u v := by
    ext i
    · rfl
    · show 2 * ((u.val i).2 + (v.val i).2) = 2 * (u.val i).2 + 2 * (v.val i).2
      ring

private def gen1 : Fin 4 → ZMod 3 × ZMod 3 := ![(1, 0), (0, 0), (1, 0), (1, 0)]
private def gen2 : Fin 4 → ZMod 3 × ZMod 3 := ![(0, 0), (1, 0), (1, 0), (2, 0)]
private def gen3 : Fin 4 → ZMod 3 × ZMod 3 := ![(0, 1), (0, 0), (0, 1), (0, 1)]
private def gen4 : Fin 4 → ZMod 3 × ZMod 3 := ![(0, 0), (0, 1), (0, 1), (0, 2)]
private def wit2 : Fin 4 → ZMod 3 × ZMod 3 := ![(1, 0), (2, 0), (0, 0), (2, 0)]
private def wit3 : Fin 4 → ZMod 3 × ZMod 3 := ![(1, 0), (1, 0), (2, 0), (0, 0)]

private lemma gen1_mem : gen1 ∈ tetraCode := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
private lemma gen2_mem : gen2 ∈ tetraCode := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
private lemma gen3_mem : gen3 ∈ tetraCode := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
private lemma gen4_mem : gen4 ∈ tetraCode := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
private lemma wit2_mem : wit2 ∈ tetraCode := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide
private lemma wit3_mem : wit3 ∈ tetraCode := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private lemma symp_zero_of_mem {u v : Fin 4 → ZMod 3 × ZMod 3}
    (hu : u ∈ tetraCode) (hv : v ∈ tetraCode) :
    (Finset.sum (Finset.univ : Finset (Fin 4)) fun i =>
      (u i).1 * (v i).2 - (v i).1 * (u i).2) = 0 := by
  rcases hu with ⟨hu1, hu2, hu3, hu4⟩
  rcases hv with ⟨hv1, hv2, hv3, hv4⟩
  rw [Fin.sum_univ_four, hu1, hu2, hu3, hu4, hv1, hv2, hv3, hv4]
  have h3 : (3 : ZMod 3) = 0 := by decide
  linear_combination
    ((u 0).1 * (v 0).2 - (v 0).1 * (u 0).2
      + (u 0).1 * (v 1).2 - (v 0).1 * (u 1).2
      + (u 1).1 * (v 0).2 - (v 1).1 * (u 0).2
      + 2 * (u 1).1 * (v 1).2 - 2 * (v 1).1 * (u 1).2) * h3

private lemma mem_of_dual {v : Fin 4 → ZMod 3 × ZMod 3}
    (hdual : ∀ u : tetraCode,
      (Finset.sum (Finset.univ : Finset (Fin 4)) fun i =>
        (v i).1 * (u.val i).2 - (u.val i).1 * (v i).2) = 0) :
    v ∈ tetraCode := by
  have hg1 := hdual ⟨gen1, gen1_mem⟩
  have hg2 := hdual ⟨gen2, gen2_mem⟩
  have hg3 := hdual ⟨gen3, gen3_mem⟩
  have hg4 := hdual ⟨gen4, gen4_mem⟩
  rw [Fin.sum_univ_four] at hg1 hg2 hg3 hg4
  simp only [gen1, gen2, gen3, gen4, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_mul, sub_zero,
    zero_sub, add_zero, zero_add] at hg1 hg2 hg3 hg4
  have h3 : (3 : ZMod 3) = 0 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -hg3 - hg4 + (v 2).1 * h3 + (v 3).1 * h3
  · linear_combination -hg3 + hg4 - (v 1).1 * h3
  · linear_combination hg1 + hg2 + (v 2).2 * h3 + (v 3).2 * h3
  · linear_combination hg1 - hg2 - (v 1).2 * h3

private lemma scalar_two_zero :
    ∀ (a b : ZMod 3) (i j : Fin 4), i ≠ j →
      (![a, b, a + b, a + 2 * b] : Fin 4 → ZMod 3) i = 0 →
      (![a, b, a + b, a + 2 * b] : Fin 4 → ZMod 3) j = 0 →
      a = 0 ∧ b = 0 := by
  decide

private lemma two_zero_imp_zero {v : Fin 4 → ZMod 3 × ZMod 3}
    (hv : v ∈ tetraCode) {i j : Fin 4} (hij : i ≠ j)
    (hi : v i = 0) (hj : v j = 0) : v = 0 := by
  rcases hv with ⟨h1, h2, h3, h4⟩
  have hfst : ∀ k : Fin 4, (v k).1 = (![(v 0).1, (v 1).1, (v 0).1 + (v 1).1, (v 0).1 + 2 * (v 1).1] : Fin 4 → ZMod 3) k := by
    intro k; fin_cases k <;> simp [h1, h2]
  have hsnd : ∀ k : Fin 4, (v k).2 = (![(v 0).2, (v 1).2, (v 0).2 + (v 1).2, (v 0).2 + 2 * (v 1).2] : Fin 4 → ZMod 3) k := by
    intro k; fin_cases k <;> simp [h3, h4]
  have hf := scalar_two_zero (v 0).1 (v 1).1 i j hij
    (by rw [← hfst i, hi]; rfl) (by rw [← hfst j, hj]; rfl)
  have hs := scalar_two_zero (v 0).2 (v 1).2 i j hij
    (by rw [← hsnd i, hi]; rfl) (by rw [← hsnd j, hj]; rfl)
  funext k
  refine Prod.ext ?_ ?_
  · rw [hfst k, hf.1, hf.2]; fin_cases k <;> decide
  · rw [hsnd k, hs.1, hs.2]; fin_cases k <;> decide

private lemma weight_gt_two {v : Fin 4 → ZMod 3 × ZMod 3}
    (hv : v ∈ tetraCode) (hne : v ≠ 0) :
    2 < (Finset.univ.filter (fun i : Fin 4 => v i ≠ 0)).card := by
  have hle1 : (Finset.univ.filter (fun i : Fin 4 => v i = 0)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    by_contra hij
    exact hne (two_zero_imp_zero hv hij hi hj)
  have hdisj : Disjoint
      (Finset.univ.filter (fun i : Fin 4 => v i ≠ 0))
      (Finset.univ.filter (fun i : Fin 4 => v i = 0)) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hi hj
  have hunion :
      (Finset.univ.filter (fun i : Fin 4 => v i ≠ 0)) ∪
      (Finset.univ.filter (fun i : Fin 4 => v i = 0)) = Finset.univ := by
    ext i
    by_cases h : v i = 0 <;> simp [h]
  have hsum :
      (Finset.univ.filter (fun i : Fin 4 => v i ≠ 0)).card +
      (Finset.univ.filter (fun i : Fin 4 => v i = 0)).card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  omega

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro hprop
  have hspec := hprop 3 1 (by decide) (by decide) (ZMod 3) (by decide) 4 (by decide)
    tetraCode tetraCode
  have hself : ∀ u : tetraCode, ∀ w : tetraCode,
      (Finset.sum (Finset.univ : Finset (Fin 1)) fun j =>
        (Finset.sum (Finset.univ : Finset (Fin 4)) fun i =>
          (u.val i).1 * (w.val i).2 - (w.val i).1 * (u.val i).2) ^ (3 ^ (j : ℕ))) = 0 := by
    intro u w
    simp only [Fin.sum_univ_one, Fin.val_zero, pow_zero, pow_one]
    exact symp_zero_of_mem u.property w.property
  have hdist : ∀ v : Fin 4 → ZMod 3 × ZMod 3,
      (∀ u : tetraCode,
        (Finset.sum (Finset.univ : Finset (Fin 1)) fun j =>
          (Finset.sum (Finset.univ : Finset (Fin 4)) fun i =>
            (v i).1 * (u.val i).2 - (u.val i).1 * (v i).2) ^ (3 ^ (j : ℕ))) = 0) →
      v ≠ 0 →
      (v ∉ tetraCode ∨ ∀ w : Fin 4 → ZMod 3 × ZMod 3, w ∈ tetraCode ↔
        ∀ u : tetraCode,
          (Finset.sum (Finset.univ : Finset (Fin 1)) fun j =>
            (Finset.sum (Finset.univ : Finset (Fin 4)) fun i =>
              (w i).1 * (u.val i).2 - (u.val i).1 * (w i).2) ^ (3 ^ (j : ℕ))) = 0) →
      2 < (Finset.univ.filter (fun i : Fin 4 => v i ≠ 0)).card := by
    intro v hdual hne _
    have hmem : v ∈ tetraCode := mem_of_dual (by
      intro u
      have hu := hdual u
      simpa only [Fin.sum_univ_one, Fin.val_zero, pow_zero, pow_one] using hu)
    exact weight_gt_two hmem hne
  have hwt : ∀ u : tetraCode,
      (Finset.univ.filter (fun i : Fin 4 => (scaleIso u).val i ≠ 0)).card =
      (Finset.univ.filter (fun i : Fin 4 => u.val i ≠ 0)).card := by
    intro u
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    show ((u.val i).1, 2 * (u.val i).2) ≠ (0, 0) ↔ u.val i ≠ (0, 0)
    constructor
    · intro h heq
      apply h
      rw [heq]
      simp
    · intro h heq
      apply h
      have h1 : (u.val i).1 = 0 := congrArg Prod.fst heq
      have h2 : 2 * (u.val i).2 = 0 := congrArg Prod.snd heq
      have h2' : (u.val i).2 = 0 := by
        have h3z : (3 : ZMod 3) = 0 := by decide
        linear_combination 2 * h2 - (u.val i).2 * h3z
      exact Prod.ext h1 h2'
  rcases hspec hself hself hdist hdist scaleIso hwt with ⟨π, τ, hdet, hact⟩
  have hpi : π.symm 0 = 0 ∨ π.symm 0 = 1 ∨ π.symm 0 = 2 ∨ π.symm 0 = 3 := by
    generalize π.symm 0 = k
    fin_cases k <;> simp
  rcases hpi with h0 | h1 | h2 | h3
  · have hg1 := hact ⟨gen1, gen1_mem⟩ 0
    have hg3 := hact ⟨gen3, gen3_mem⟩ 0
    rw [h0] at hg1 hg3
    have h00 : τ 0 0 0 = 1 := by
      have := congrArg Prod.fst hg1
      simpa [scaleIso, scaleMap, gen1] using this.symm
    have h10 : τ 0 1 0 = 0 := by
      have := congrArg Prod.snd hg1
      simpa [scaleIso, scaleMap, gen1] using this.symm
    have h01 : τ 0 0 1 = 0 := by
      have := congrArg Prod.fst hg3
      simpa [scaleIso, scaleMap, gen3] using this.symm
    have h11 : τ 0 1 1 = 2 := by
      have := congrArg Prod.snd hg3
      simpa [scaleIso, scaleMap, gen3] using this.symm
    have hd := hdet 0
    rw [Matrix.det_fin_two, h00, h10, h01, h11] at hd
    have hne : (1 : ZMod 3) * 2 - 0 * 0 ≠ 1 := by decide
    exact hne hd
  · have hg1 := hact ⟨gen1, gen1_mem⟩ 0
    rw [h1] at hg1
    have hfst := congrArg Prod.fst hg1
    simp [scaleIso, scaleMap, gen1] at hfst
  · have hw2 := hact ⟨wit2, wit2_mem⟩ 0
    rw [h2] at hw2
    have hfst := congrArg Prod.fst hw2
    simp [scaleIso, scaleMap, wit2] at hfst
  · have hw3 := hact ⟨wit3, wit3_mem⟩ 0
    rw [h3] at hw3
    have hfst := congrArg Prod.fst hw3
    simp [scaleIso, scaleMap, wit3] at hfst
