import Solution.Certificate.Integer

/-!
# Directed rounding for logarithms of natural numbers

Each squaring doubles the logarithm. Divide the result by an exact
power of two, retaining at least sixty binary digits when truncating.
The lower and upper calculations round in opposite directions.
-/

namespace Solution.Certificate
open stoch_to_det FiniteInfo Finset Real
noncomputable section

def bits (up : Bool) : ℕ → ℕ → ℕ
  | 0, x => x.log2 + up.toNat
  | k+1, x =>
    let s := (x*x).log2 - 60
    2^k * s + bits up k (x*x / 2^s + up.toNat)

lemma lg_nat (j : ℕ) : lg ((2:ℝ)^j) = j := by
  rw [lg_eq_log_div,log_pow,mul_div_cancel_right₀ _ (log_pos one_lt_two).ne']

lemma lg_incr {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : lg x ≤ lg y := by
  rw [lg_eq_log_div,lg_eq_log_div]
  exact div_le_div_of_nonneg_right (log_le_log hx h) (log_pos one_lt_two).le

lemma whole {x : ℕ} (hx : 0 < x) : (x.log2 : ℝ) ≤ lg x ∧ lg x ≤ x.log2 + 1 := by
  have h := Nat.log2_eq_iff hx.ne' |>.mp (rfl : x.log2 = x.log2)
  constructor
  · rw [← lg_nat x.log2]
    exact lg_incr (by positivity) (by exact_mod_cast h.1)
  · rw [← Nat.cast_succ, ← lg_nat (x.log2+1)]
    exact lg_incr (by positivity) (by exact_mod_cast h.2.le)

lemma scaled_log {x : ℕ} (hx : 0 < x) (s : ℕ) :
    lg ((x:ℝ)*x / 2^s) = 2*lg x - s := by
  have hl : 0 < Real.log 2 := log_pos one_lt_two
  rw [lg_eq_log_div,log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,lg_eq_log_div]
  field_simp
  ring

lemma distance {x : ℕ} (hx : 0 < x) :
    let s := (x*x).log2 - 60
    let y := x*x / (2^s : ℕ)
    0 < y ∧ lg y ≤ 2*lg x - s ∧ 2*lg x - s ≤ lg ((y:ℝ)+1) := by
  intro s y
  have hd : 0 < (2^s : ℕ) := by positivity
  have hy : 0 < y := Nat.div_pos
    ((Nat.le_log2 (by positivity : x*x ≠ 0)).mp (Nat.sub_le _ _)) hd
  refine ⟨hy,?_⟩
  rw [← scaled_log hx]
  constructor
  · apply lg_incr (by positivity)
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self (x*x) (2^s)
  · apply lg_incr (by positivity)
    rw [div_le_iff₀ (by positivity)]
    have h := Nat.lt_mul_div_succ (x*x) hd
    rw [mul_comm ((y:ℝ)+1)]
    exact_mod_cast h.le

theorem digit_bounds {x : ℕ} (hx : 0 < x) (k : ℕ) :
    (bits false k x : ℝ) ≤ 2^k * lg x ∧ 2^k * lg x ≤ bits true k x := by
  induction k generalizing x with
  | zero => simpa [bits] using whole hx
  | succ k ih =>
    let s := (x*x).log2 - 60
    let y := x*x / (2^s : ℕ)
    obtain ⟨hy,h₁,h₂⟩ := distance hx
    have hl := (ih hy).1
    have hu := (ih (Nat.succ_pos y)).2
    rw [Nat.cast_succ] at hu
    simp only [bits,Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Nat.cast_add,Nat.cast_mul,
      Nat.cast_pow,Nat.cast_ofNat,pow_succ]
    have ht : 0 ≤ (2 : ℝ)^k := by positivity
    constructor
    · linarith only [hl,mul_le_mul_of_nonneg_left h₁ ht]
    · unfold y s at hu
      linarith only [hu,mul_le_mul_of_nonneg_left h₂ ht]

def lower (k d i : ℕ) := if i = 0 then 0 else bits false k d - bits true k i
def upper (k d i : ℕ) := if i = 0 then 0 else bits true k d - bits false k i

theorem log_bounds {d : ℕ} (hd : 0 < d) (k : ℕ) (i : ℕ) (hi : i ≤ d) :
    (lower k d i : ℝ) ≤ (↑(2^k : ℕ) : ℝ) * (-lg ((i:ℝ)/d)) ∧
      (↑(2^k : ℕ) : ℝ) * (-lg ((i:ℝ)/d)) ≤ upper k d i := by
  by_cases h : i = 0
  · simp [h,lower,upper,lg_eq_log_div]
  have hp : 0 < i := Nat.pos_of_ne_zero h
  have hre : -lg ((i:ℝ)/d) = lg d - lg i := by
    rw [lg_eq_log_div,log_div (by positivity) (by positivity),lg_eq_log_div,lg_eq_log_div]
    ring
  simp only [lower,upper,if_neg h,Nat.cast_pow,Nat.cast_ofNat,hre,mul_sub]
  have h₁ := digit_bounds hd k
  have h₂ := digit_bounds hp k
  have hn : 2^k * lg i ≤ 2^k * lg d :=
    mul_le_mul_of_nonneg_left (lg_incr (by positivity) (by exact_mod_cast hi)) (by positivity)
  constructor
  · rcases le_total (bits true k i) (bits false k d) with hl|hl
    · rw [Nat.cast_sub hl]
      exact sub_le_sub h₁.1 h₂.2
    rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero]
    exact sub_nonneg.mpr hn
  · have hu : bits false k i ≤ bits true k d := by
      exact_mod_cast h₂.1.trans (hn.trans h₁.2)
    rw [Nat.cast_sub hu]
    exact sub_le_sub h₁.2 h₂.1

end
end Solution.Certificate
