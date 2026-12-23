import Solution.Moments.Hyperbolic

/-!
# Expectations under a pair of product measures

Two independent pairs may exchange observations on an arbitrary block.
This gives independence of any two functions using disjoint coordinates.
-/

namespace Solution.Signals
open stoch_to_det Finset Real
noncomputable section

section Means

variable {Ω ι : Type} [Fintype Ω] {r : Ω → ℝ}

def avg (r : Ω → ℝ) (f : Ω → ℝ) := ∑ x, r x * f x

lemma avg_mono (hr : IsPMF r) {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    avg r f ≤ avg r g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hr.nonneg x)

lemma avg_congr (r : Ω → ℝ) {f g : Ω → ℝ} (h : ∀ x, f x = g x) :
    avg r f = avg r g := congrArg _ (funext h)

lemma avg_nonneg (hr : IsPMF r) {f : Ω → ℝ} (h : ∀ x, 0 ≤ f x) : 0 ≤ avg r f :=
  sum_nonneg fun x _ => mul_nonneg (hr.nonneg x) (h x)

lemma avg_fix (hr : IsPMF r) (a : ℝ) : avg r (fun _ => a) = a := by
  rw [avg, ← sum_mul, mass_one hr, one_mul]

lemma avg_plus (r : Ω → ℝ) (f g : Ω → ℝ) :
    avg r (fun x => f x + g x) = avg r f + avg r g := by
  simp only [avg, mul_add, sum_add_distrib]

lemma avg_minus (r : Ω → ℝ) (f g : Ω → ℝ) :
    avg r (fun x => f x - g x) = avg r f - avg r g := by
  simp only [avg, mul_sub, sum_sub_distrib]

lemma avg_scale (r : Ω → ℝ) (a : ℝ) (f : Ω → ℝ) :
    avg r (fun x => a * f x) = a * avg r f := by
  simp only [avg, mul_sum, mul_left_comm a]

lemma avg_sum (r : Ω → ℝ) (S : Finset ι) (f : ι → Ω → ℝ) :
    avg r (fun x => ∑ i ∈ S, f i x) = ∑ i ∈ S, avg r (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

end Means

variable {n : ℕ} {r : Cube n → ℝ} {q : Fin n → Bit → ℝ}

lemma avg_fst (hr : IsPMF r) (f : Cube n → ℝ) :
    avg (pair r) (fun z => f z.1) = avg r f := by
  rw [avg, Fintype.sum_prod_type]
  simp only [pair, ← sum_mul, ← mul_sum, mass_one hr, mul_one, avg]

lemma avg_snd (hr : IsPMF r) (f : Cube n → ℝ) :
    avg (pair r) (fun z => f z.2) = avg r f := by
  rw [avg, Fintype.sum_prod_type, sum_comm]
  simp only [pair, ← sum_mul, mass_one hr, one_mul, avg]

lemma avg_pair (r : Cube n → ℝ) (f g : Cube n → ℝ) :
    avg (pair r) (fun z => f z.1 * g z.2) = avg r f * avg r g := by
  rw [avg, Fintype.sum_prod_type, avg, avg, sum_mul]
  exact sum_congr rfl fun x _ => by
    rw [mul_sum]
    exact sum_congr rfl fun y _ => by unfold pair; ring

def Sees (S : Finset (Fin n)) (f : Samples n → ℝ) : Prop :=
  ∀ z w : Samples n, (∀ i ∈ S, z.1 i = w.1 i) → (∀ i ∈ S, z.2 i = w.2 i) → f z = f w

lemma sees_jump (S : Finset (Fin n)) : Sees S (jump S) := by
  intro z w h₁ h₂
  unfold jump block
  rw [sum_congr rfl (fun i hi => congrArg spin (h₁ i hi)),
    sum_congr rfl (fun i hi => congrArg spin (h₂ i hi))]

lemma sees_mid (S : Finset (Fin n)) : Sees S (mid S) := by
  intro z w h₁ h₂
  unfold mid block
  rw [sum_congr rfl (fun i hi => congrArg spin (h₁ i hi)),
    sum_congr rfl (fun i hi => congrArg spin (h₂ i hi))]

lemma Sees.power {S : Finset (Fin n)} {f : Samples n → ℝ}
    (h : Sees S f) (k : ℕ) : Sees S (fun z => f z ^ k) :=
  fun z w e e' => congrArg (fun x => x ^ k) (h z w e e')

def shuffle (S : Finset (Fin n)) (y : Samples n × Samples n) : Samples n × Samples n :=
  let a := exchange S (y.1.1,y.2.1)
  let b := exchange S (y.1.2,y.2.2)
  ((a.1,b.1),(a.2,b.2))

lemma shuffle_twice (S : Finset (Fin n)) (y : Samples n × Samples n) :
    shuffle S (shuffle S y) = y := by
  ext i <;> by_cases hi : i ∈ S <;> simp [shuffle, exchange, hi]

def shuffleEquiv (S : Finset (Fin n)) : Samples n × Samples n ≃ Samples n × Samples n :=
  ⟨shuffle S, shuffle S, shuffle_twice S, shuffle_twice S⟩

lemma shuffle_law (S : Finset (Fin n)) (q : Fin n → Bit → ℝ) (y : Samples n × Samples n) :
    pair (tensor q) (shuffle S y).1 * pair (tensor q) (shuffle S y).2 =
      pair (tensor q) y.1 * pair (tensor q) y.2 := by
  unfold shuffle pair
  have ha := exchange_tensor S q (y.1.1,y.2.1)
  have hb := exchange_tensor S q (y.1.2,y.2.2)
  unfold pair at ha hb
  rw [mul_mul_mul_comm, ha, hb, mul_mul_mul_comm]

lemma independent (hq : ∀ i, IsPMF (q i)) {S T : Finset (Fin n)} (hd : Disjoint S T)
    {f g : Samples n → ℝ} (hf : Sees S f) (hg : Sees T g) :
    avg (pair (tensor q)) (fun z => f z * g z) =
      avg (pair (tensor q)) f * avg (pair (tensor q)) g := by
  let W := pair (tensor q)
  let F := fun y : Samples n × Samples n => W y.1 * W y.2 * (f y.1 * g y.1)
  have hh (y : Samples n × Samples n) : F (shuffle S y) = W y.1 * g y.1 * (W y.2 * f y.2) := by
    have he : f (shuffle S y).1 = f y.2 := by
      apply hf <;> intro i hi <;> simp [shuffle, exchange, hi]
    have he' : g (shuffle S y).1 = g y.1 := by
      apply hg <;> intro i hi <;> simp [shuffle, exchange, disjoint_left.mp hd.symm hi]
    unfold F W
    rw [shuffle_law, he, he']
    ring
  have h : ∑ y, F (shuffle S y) = ∑ y, F y := Equiv.sum_comp (shuffleEquiv S) F
  simp_rw [hh] at h
  rw [Fintype.sum_prod_type F, Fintype.sum_prod_type] at h
  have hw : ∑ z, W z = 1 := mass_one (pair_pmf (tensor_pmf hq))
  simp only [F, ← mul_sum, ← sum_mul, hw, mul_one] at h
  unfold avg
  exact h.symm.trans (mul_comm _ _)

lemma avg_exchange (q : Fin n → Bit → ℝ) (S : Finset (Fin n)) (f : Samples n → ℝ) :
    avg (pair (tensor q)) (fun z => f (exchange S z)) = avg (pair (tensor q)) f := by
  have he : ∑ z, pair (tensor q) (exchange S z) * f (exchange S z) =
      ∑ z, pair (tensor q) z * f z :=
    Equiv.sum_comp (exchangeEquiv S) (fun z => pair (tensor q) z * f z)
  simp_rw [exchange_tensor] at he
  exact he

end
end Solution.Signals
