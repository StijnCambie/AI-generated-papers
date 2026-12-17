/- Erdős problem 1045 for odd orders. Lean and Mathlib v4.28.0.
   Read the statement at the end, in ShortChords.erdos1045.
   Only the exact rational grid calculation uses native_decide. -/
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! ## Basic -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

def step (N : ℝ) := π / (4*N)
def sn (N : ℝ) (j : ℕ) := sin (j * step N)
def cs (N : ℝ) (j : ℕ) := cos (j * step N)
def phi (x : ℝ) := x-1-log x
def loss (t x : ℝ) := phi x - t/2*(x-1)^2
def gain (X : Fin n → ℕ → ℝ) (k : ℕ) := ∑ i, (X i k - 1)
def logs (X : Fin n → ℕ → ℝ) (k : ℕ) := ∑ i, log (X i k)
def shift (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
def vec (z : Fin n → ℂ) (i : Fin n) (k : ℕ) := z (shift i k) - z i
def chord (z : Fin n → ℂ) (i : Fin n) (k : ℕ) : ℝ := ‖z (shift i k) - z i‖
def ratios (z : Fin n → ℂ) (R : ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  chord z i k / (2 * R * sn ((n:ℝ)/4) k)
def cross (z w : ℂ) := z.re * w.im - z.im * w.re
def Counterclockwise (z : Fin n → ℂ) : Prop :=
  Function.Injective z ∧ ∀ i j, j ≠ i → j ≠ shift i 1 →
    0 < cross (z (shift i 1)-z i) (z j-z i)
def DiameterTwo (z : Fin n → ℂ) : Prop := ∀ i j, ‖z i - z j‖ ≤ 2
def perimeter (z : Fin n → ℂ) : ℝ := ∑ i, chord z i 1
def reference (n m : ℕ) : ℝ := 1 / sn ((n:ℝ)/4) m
def discriminant (z : Fin n → ℂ) : ℝ :=
  ∏ i, ∏ j ∈ univ.erase i, ‖z i - z j‖
def RegularOdd (z : Fin n → ℂ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 →
    chord (z ∘ σ) i k = 2 * reference n (n/2) * sn ((n:ℝ)/4) k
def FullOdd : Prop :=
  ∀ (n : ℕ) (z : Fin n → ℂ), 3 ≤ n → Odd n → DiameterTwo z →
    let M := (n:ℝ)^n / (cos (π/(2*(n:ℝ))))^(n*(n-1))
    discriminant z ≤ M ∧ (discriminant z = M ↔ RegularOdd z)
def FullComparison : Prop :=
  ∀ (n q : ℕ) (z : Fin n → ℂ) (R : ℝ), 2 ≤ q → 4*q ≤ n → 0 < R →
    Counterclockwise z → perimeter z = n * (2 * R * sn ((n:ℝ)/4) 1) →
    let X := ratios z R
    let L := (2*(n:ℝ)/5-q) * gain X q
    let H := -(∑ a ∈ Ico 1 q, logs X a)
    L ≤ H ∧ (L = H ↔ ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → X i k = 1)

/-- Lemma 3, with sums throughout. -/
def ShortEstimate : Prop :=
  ∀ {n : ℕ} {z : Fin n → ℂ} {R : ℝ} {q : ℕ} {w t : ℕ → ℝ},
    2 ≤ q → 4*q ≤ n → 0 < R → Counterclockwise z →
    perimeter z ≤ n * (2 * R * sn ((n:ℝ)/4) 1) →
    (∀ j, 1 ≤ j → j ≤ q → 1 ≤ w j) →
    (∑ j ∈ Ico 1 (q+1), w j) ≤ 2*(n:ℝ)/5 - 1 →
    (∀ a, 1 ≤ a → a < q → 0 ≤ t a ∧ t a ≤ 4*a/(5*((n:ℝ)/4)+4*a) ∧
        ∀ i, t a ≤ 1/(1+ratios z R i a)) →
    let X := ratios z R
    let D₁ := ∑ k ∈ Ico 1 (q+1), w k * gain X k
    let D₂ := ∑ a ∈ Ico 1 q, ∑ i, loss (t a) (X i a)
    D₁ ≤ D₂ ∧ (D₁ = D₂ ↔ ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → X i k = 1)

theorem shift_shift (i : Fin n) (a b : ℕ) :
    shift (shift i a) b = shift i (a+b) := by
  apply Fin.ext
  simp [shift, Nat.mod_add_mod, Nat.add_assoc]

def permShift (n : ℕ) [NeZero n] (a : ℕ) : Equiv.Perm (Fin n) :=
  Equiv.addRight (⟨a%n,Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n)
theorem permShift_apply [NeZero n] (i : Fin n) (a : ℕ) :
    permShift n a i = shift i a := by
  apply Fin.ext
  simp [permShift, shift, Fin.val_add, Nat.add_mod_mod]
theorem sum_shift [NeZero n] (b : ℕ) (f : Fin n → ℝ) :
    ∑ i, f (shift i b) = ∑ i, f i := by
  simpa only [permShift_apply] using Equiv.sum_comp (permShift n b) f
theorem shift_ne (i : Fin n) {a b : ℕ} (hab : a < b) (hb : b < n) :
    shift i a ≠ shift i b := by
  intro h
  have E := congrArg Fin.val h
  change (i.val+a)%n = (i.val+b)%n at E
  have hv := i.isLt
  by_cases h₁ : i.val+a < n
  · rw [Nat.mod_eq_of_lt h₁] at E
    by_cases h₂ : i.val+b < n
    · rw [Nat.mod_eq_of_lt h₂] at E
      omega
    · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val+b),
        Nat.mod_eq_of_lt (by omega : i.val+b-n < n)] at E
      omega
  · rw [Nat.mod_eq_sub_mod (by omega : n ≤ i.val+a),
      Nat.mod_eq_of_lt (by omega : i.val+a-n < n),
      Nat.mod_eq_sub_mod (by omega : n ≤ i.val+b),
      Nat.mod_eq_of_lt (by omega : i.val+b-n < n)] at E
    omega
theorem shift_zero (i : Fin n) : shift i 0 = i := by
  apply Fin.ext
  simp [shift,Nat.mod_eq_of_lt i.isLt]
theorem vec_ne (hz : Counterclockwise z) (i : Fin n) {d : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    vec z i d ≠ 0 := by
  have h := shift_ne i (show 0 < d by omega) hdn
  rw [shift_zero] at h
  exact sub_ne_zero.mpr (hz.1.ne (Ne.symm h))
theorem standard_step (n : ℕ) : step ((n:ℝ)/4) = π/n := by
  rw [step,show 4*((n:ℝ)/4)=(n:ℝ) by ring]
theorem standard_sin {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    0 < sn ((n:ℝ)/4) k := by
  have hn : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [sn,standard_step]
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ hn,mul_comm]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hkn) pi_pos
theorem ratio_eq {R : ℝ} (hR : 0 < R) (i : Fin n) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ratios z R i k = 1 ↔ ‖vec z i k‖ = 2*R*sn ((n:ℝ)/4) k :=
  div_eq_one_iff_eq (mul_pos (by positivity) (standard_sin hk hkn)).ne'

end ShortChords
end

/-! ## Product -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

variable {m : ℕ}

theorem radius_pos (hm : 1 ≤ m) (hn : n = 2*m+1) : 0 < reference n m :=
  one_div_pos.mpr (standard_sin hm (by omega))

def root (n : ℕ) := Complex.exp (Complex.I * ((2*step ((n:ℝ)/4) : ℝ):ℂ))

theorem root_primitive (hn : 0 < n) : IsPrimitiveRoot (root n) n := by
  convert Complex.isPrimitiveRoot_exp n hn.ne' using 1
  unfold root
  rw [standard_step]
  push_cast
  congr 1
  ring

theorem rot_norm {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    ‖root n ^ k - 1‖ = 2*sn ((n:ℝ)/4) k := by
  let h := step ((n:ℝ)/4)
  have he : (k:ℂ) * (Complex.I * ((2*h : ℝ):ℂ)) = Complex.I * ((2*(k*h) : ℝ):ℂ) := by
    push_cast
    ring
  rw [root,← Complex.exp_nat_mul,he,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2*(k*h)/2=k*h by ring,Real.norm_eq_abs]
  exact abs_of_pos (mul_pos (by norm_num) (standard_sin hk hkn))

theorem reference_row (hn : 0 < n) (R : ℝ) :
    ∏ k ∈ Ico 1 n, (2*R*sn ((n:ℝ)/4) k) = R^(n-1) * n := by
  let r := root n
  have hr : IsPrimitiveRoot r n := root_primitive hn
  have E : ∏ k ∈ Ico 1 n, (1-r^k) = (n:ℂ) := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [prod_Ico_eq_prod_range,hm]
    rw [hm] at hr
    simpa [Nat.add_comm] using hr.prod_one_sub_pow_eq_order
  have h := congrArg (fun w : ℂ => ‖w‖) E
  simp only [norm_prod,Complex.norm_natCast] at h
  have F : (∏ k ∈ Ico 1 n, 2*sn ((n:ℝ)/4) k) = (n:ℝ) := by
    refine Eq.trans ?_ h
    refine prod_congr rfl fun k hk => ?_
    rw [norm_sub_rev]
    exact (rot_norm (mem_Ico.mp hk).1 (mem_Ico.mp hk).2).symm
  simp_rw [show ∀ x : ℝ, 2*R*x=R*(2*x) by intro x; ring]
  rw [prod_mul_distrib,prod_const,Nat.card_Ico,F]

theorem chord_row (z : Fin n → ℂ) (i : Fin n) :
    ∏ k ∈ Ico 1 n, chord z i k = ∏ j ∈ univ.erase i, ‖z i - z j‖ := by
  refine prod_bij (fun k _ => shift i k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have H := shift_ne i (show 0 < k by omega) hu
    rw [shift_zero] at H
    exact mem_erase.mpr ⟨Ne.symm H,mem_univ _⟩
  · intro a ha b hb he
    rcases lt_trichotomy a b with h|h|h
    · exact (shift_ne i h (mem_Ico.mp hb).2 he).elim
    · exact h
    · exact (shift_ne i h (mem_Ico.mp ha).2 he.symm).elim
  · intro j hj
    have H : j.val ≠ i.val := fun he => (mem_erase.mp hj).1 (Fin.ext he)
    by_cases h : i.val < j.val
    · refine ⟨j.val-i.val,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      apply Fin.ext
      simp only [shift,Nat.add_sub_of_le h.le,Nat.mod_eq_of_lt j.isLt]
    · refine ⟨n+j.val-i.val,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
      apply Fin.ext
      simp only [shift,Nat.add_sub_of_le (by omega : i.val ≤ n+j.val),Nat.add_mod_left,
        Nat.mod_eq_of_lt j.isLt]
  · intro k _
    exact norm_sub_rev _ _

def model (n : ℕ) (R : ℝ) := (n:ℝ)^n * R^(n*(n-1))

theorem prod_ratios (z : Fin n → ℂ) (hn : 0 < n) (R : ℝ) :
    (∏ k ∈ Ico 1 n, ∏ i, ratios z R i k) = discriminant z / model n R := by
  rw [prod_comm]
  unfold ratios
  simp_rw [prod_div_distrib,chord_row,reference_row hn]
  rw [prod_const,card_univ,Fintype.card_fin,mul_pow,← pow_mul,
      Nat.mul_comm (n-1) n,mul_comm (R^_)]
  rfl

theorem mirror_logs (z : Fin n → ℂ) (R : ℝ) {k : ℕ} (hk : k < n) :
    logs (ratios z R) (n-k) = logs (ratios z R) k := by
  haveI : NeZero n := ⟨by omega⟩
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have he : sn ((n:ℝ)/4) (n-k) = sn ((n:ℝ)/4) k := by
    rw [sn,sn,standard_step,Nat.cast_sub hk.le,
      show ((n:ℝ)-k)*(π/n) = π-k*(π/n) by field_simp,sin_pi_sub]
  unfold logs
  rw [← sum_shift k (fun i => log (ratios z R i (n-k)))]
  refine sum_congr rfl fun i _ => ?_
  have h : shift i n = i := by
    apply Fin.ext
    simp [shift,Nat.mod_eq_of_lt i.isLt]
  rw [ratios,ratios,chord,chord,shift_shift,Nat.add_sub_of_le hk.le,h,he,norm_sub_rev]

theorem log_ratio {R : ℝ} (hR : 0 < R) (hn : n = 2*m+1) (hz : Function.Injective z) :
    log (discriminant z / model n R) =
      2 * ∑ k ∈ Ico 1 (m+1), logs (ratios z R) k := by
  have hx (k : ℕ) (hk : k ∈ Ico 1 n) (i : Fin n) : 0 < ratios z R i k := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have H := shift_ne i (show 0 < k by omega) hu
    rw [shift_zero] at H
    exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne (Ne.symm H))))
      (mul_pos (by positivity) (standard_sin hl hu))
  rw [← prod_ratios z (by omega),log_prod (fun k hk =>
      (prod_pos (fun i _ => hx k hk i)).ne')]
  have hlog : ∀ k ∈ Ico 1 n, log (∏ i, ratios z R i k) = logs (ratios z R) k :=
    fun k hk => log_prod (fun i _ => (hx k hk i).ne')
  rw [sum_congr rfl hlog,← sum_Ico_consecutive _ (by omega : 1 ≤ m+1) (by omega : m+1 ≤ n),
    two_mul]
  congr 1
  apply sum_bij' (fun k _ => n-k) (fun k _ => n-k)
  all_goals intros k hk; simp only [mem_Ico] at *
  all_goals first | omega | exact (mirror_logs z R (by omega : k<n)).symm

theorem discriminant_pos (hz : Function.Injective z) : 0 < discriminant z :=
  prod_pos fun _ _ => prod_pos fun _ hj =>
    norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne (Ne.symm (mem_erase.mp hj).1)))

theorem model_formula (hn : n = 2*m+1) :
    model n (reference n m) = (n:ℝ)^n / (cos (π/(2*(n:ℝ))))^(n*(n-1)) := by
  have hn' : (n:ℝ) = 2*m+1 := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  have he : (m:ℝ)*(π/n) = π/2 - π/(2*(n:ℝ)) := by
    field_simp
    linarith [congrArg (fun x : ℝ => x*π) hn']
  rw [model,reference,sn,standard_step,he,sin_pi_div_two_sub,div_pow,one_pow,mul_one_div]

theorem discriminant_perm (z : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    discriminant (z ∘ σ) = discriminant z := by
  unfold discriminant
  rw [← Equiv.prod_comp σ (fun i => ∏ j ∈ univ.erase i, ‖z i - z j‖)]
  refine prod_congr rfl fun i _ => ?_
  apply prod_bij' (fun j _ => σ j) (fun j _ => σ.symm j)
  · intro j hj
    simpa using hj
  · intro j hj
    exact mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (by rw [← h,Equiv.apply_symm_apply]),
      mem_univ _⟩
  · intros; simp
  · intros; simp
  · intros; rfl

theorem regular_product (hm : 1 ≤ m) (hn : n = 2*m+1) (hz : RegularOdd z) :
    discriminant z = (n:ℝ)^n / (cos (π/(2*(n:ℝ))))^(n*(n-1)) := by
  obtain ⟨σ,hσ⟩ := hz
  have hn2 : n/2=m := by omega
  rw [hn2] at hσ
  let R := reference n m
  have hR := radius_pos hm hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hM : 0 < model n (reference n m) := by unfold model; positivity
  rw [← discriminant_perm z σ,← model_formula hn,← div_eq_one_iff_eq hM.ne',
    ← prod_ratios _ (show 0<n by omega)]
  have he (k : ℕ) (hk : 1 ≤ k) (hmk : k ≤ m) (i : Fin n) :
      ratios (z ∘ σ) R i k = 1 :=
    (ratio_eq hR i hk (by omega)).mpr (hσ i k hk hmk)
  refine prod_eq_one fun k hk => prod_eq_one fun i _ => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  by_cases h : k ≤ m
  · exact he k hl h i
  have H := he (n-k) (by omega) (by omega) (shift i k)
  have hh : shift i n = i := by
    apply Fin.ext
    simp [shift,Nat.mod_eq_of_lt i.isLt]
  have hs : sn ((n:ℝ)/4) (n-k) = sn ((n:ℝ)/4) k := by
    rw [sn,sn,standard_step,Nat.cast_sub hu.le,
      show ((n:ℝ)-k)*(π/n) = π-k*(π/n) by field_simp,sin_pi_sub]
  rw [ratios,chord,shift_shift,Nat.add_sub_of_le hu.le,hh,hs,norm_sub_rev] at H
  exact H

def regularPoints (n : ℕ) (c u : ℂ) (i : Fin n) := c + u * root n ^ i.val

theorem regular_chord (c u : ℂ) (i : Fin n) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    chord (regularPoints n c u) i k = 2*‖u‖*sn ((n:ℝ)/4) k := by
  have H : root n ^ ((i.val+k)%n) = root n ^ (i.val+k) := by
    have ho := (root_primitive (show 0<n by omega)).eq_orderOf
    simpa only [← ho] using pow_mod_orderOf (root n) (i.val+k)
  have he : regularPoints n c u (shift i k) - regularPoints n c u i =
      u * root n ^ i.val * (root n ^ k - 1) := by
    simp only [regularPoints,shift,H,pow_add]
    ring
  have hr : ‖root n‖ = 1 := by rw [root,mul_comm,Complex.norm_exp_ofReal_mul_I]
  rw [chord,he,norm_mul,norm_mul,norm_pow,hr,one_pow,mul_one,rot_norm hk hkn]
  ring

theorem reference_feasible (hm : 1 ≤ m) (hn : n = 2*m+1) (c u : ℂ)
    (hu : ‖u‖ = reference n m) : DiameterTwo (regularPoints n c u) := by
  let z := regularPoints n c u
  have H (i j : Fin n) (h : i < j) : ‖z i - z j‖ ≤ 2 := by
    obtain ⟨a,k,hk,hkm,E⟩ : ∃ a : Fin n, ∃ k : ℕ, 1 ≤ k ∧ k ≤ m ∧
        ‖z i-z j‖ = chord z a k := by
      by_cases h' : j.val-i.val ≤ m
      · refine ⟨i,j.val-i.val,by omega,h',?_⟩
        have e : shift i (j.val-i.val) = j := by
          apply Fin.ext
          simp [shift,Nat.add_sub_of_le (show i.val ≤ j.val from h.le),Nat.mod_eq_of_lt j.isLt]
        rw [chord,e,norm_sub_rev]
      · refine ⟨j,n+i.val-j.val,by omega,by omega,?_⟩
        have e : shift j (n+i.val-j.val) = i := by
          apply Fin.ext
          simp [shift,Nat.add_sub_of_le (by omega : j.val ≤ n+i.val),Nat.add_mod_left,
            Nat.mod_eq_of_lt i.isLt]
        rw [chord,e]
    have hl := standard_sin hm (show m < n by omega)
    have h₀ : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hab : (k:ℝ) ≤ m := by exact_mod_cast hkm
    have hb : 2*(m:ℝ) ≤ n := by exact_mod_cast (show 2*m ≤ n by omega)
    have hs : sn ((n:ℝ)/4) k ≤ sn ((n:ℝ)/4) m := by
      rw [sn,sn,standard_step]
      apply sin_le_sin_of_le_of_le_pi_div_two
      · exact le_trans (by linarith [pi_pos]) (show 0≤(k:ℝ)*(π/n) by positivity)
      · rw [← mul_div_assoc,div_le_iff₀ h₀]
        linarith [mul_le_mul_of_nonneg_right hb pi_pos.le]
      · exact mul_le_mul_of_nonneg_right hab (by positivity)
    rw [E,regular_chord c u a hk (by omega),hu,reference]
    field_simp
    linarith
  intro i j
  rcases lt_trichotomy i j with h|h|h
  · exact H i j h
  · simp [h]
  · rw [norm_sub_rev]; exact H j i h

theorem sharp_example (hn : 3 ≤ n) (ho : Odd n) :
    ∃ z : Fin n → ℂ, DiameterTwo z ∧
      discriminant z = (n:ℝ)^n / (cos (π/(2*(n:ℝ))))^(n*(n-1)) := by
  obtain ⟨m,he⟩ := ho
  have hm : 1 ≤ m := by omega
  let u := (reference n m : ℂ)
  have hu : ‖u‖ = reference n m := by
    rw [show u = (reference n m : ℂ) by rfl,Complex.norm_real,Real.norm_eq_abs,
        abs_of_pos (radius_pos hm he)]
  refine ⟨regularPoints n 0 u,reference_feasible hm he 0 u hu,regular_product hm he
    ⟨Equiv.refl _,?_⟩⟩
  intro i k hk hkn
  change chord (regularPoints n 0 u) i k = _
  rw [regular_chord _ _ _ hk (by omega),hu,show n/2=m by omega]

end ShortChords
end

/-! ## Extremum -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

open Filter
open scoped Topology
def Maximizes (z : Fin n → ℂ) : Prop :=
  ∀ y : Fin n → ℂ, DiameterTwo y → discriminant y ≤ discriminant z

theorem exists_maximum (hn : 0 < n) :
    ∃ z : Fin n → ℂ, DiameterTwo z ∧ Maximizes z := by
  let S := {z : Fin n → ℂ | DiameterTwo z} ∩ Metric.closedBall 0 2
  have hc : IsClosed {z : Fin n → ℂ | DiameterTwo z} := by
    unfold DiameterTwo
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      isClosed_le (by fun_prop) continuous_const
  have hS : IsCompact S := (isCompact_closedBall _ _).of_isClosed_subset
    (hc.inter Metric.isClosed_closedBall) Set.inter_subset_right
  have hne : S.Nonempty := by
    refine ⟨0,fun i j => by simp, Metric.mem_closedBall_self (by norm_num)⟩
  have hcont : Continuous (discriminant (n:=n)) := by
    unfold discriminant
    fun_prop
  obtain ⟨z,hz,hm⟩ := hS.exists_isMaxOn hne hcont.continuousOn
  refine ⟨z,hz.1,?_⟩
  intro y hd
  let j : Fin n := ⟨0,hn⟩
  let v (i : Fin n) := y i - y j
  have hv : v ∈ S := by
    constructor
    · intro a b
      simpa [v] using hd a b
    · rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤2)]
      exact fun i => hd i j
  have he : discriminant v = discriminant y := by simp [discriminant,v]
  rw [← he]
  exact hm hv

def complexProd (z : Fin n → ℂ) : ℂ := ∏ i, ∏ j ∈ univ.erase i, (z i - z j)

theorem norm_complexProd (z : Fin n → ℂ) : ‖complexProd z‖ = discriminant z := by
  simp [complexProd,discriminant,norm_prod]

theorem collision {i j : Fin n} (hne : j ≠ i) (h : z i = z j) : complexProd z = 0 :=
  prod_eq_zero (mem_univ i) (prod_eq_zero (mem_erase.mpr ⟨hne,mem_univ _⟩) (sub_eq_zero.mpr h))

theorem distinct_of_positive (hp : 0 < discriminant z) : Function.Injective z := by
  intro i j h
  by_contra he
  rw [← norm_complexProd,collision (Ne.symm he) h,norm_zero] at hp
  exact lt_irrefl _ hp

def move (z : Fin n → ℂ) (i : Fin n) (w : ℂ) (j : Fin n) := if j=i then w else z j

theorem free_move (hd : DiameterTwo z) (i : Fin n) (hs : ∀ j, ‖z i - z j‖ < 2) :
    ∀ᶠ w in 𝓝 (z i), DiameterTwo (move z i w) := by
  have he : ∀ᶠ w in 𝓝 (z i), ∀ j, ‖w - z j‖ < 2 := by
    rw [eventually_all]
    exact fun j => (show ContinuousAt (fun w : ℂ => ‖w-z j‖) (z i) by fun_prop).eventually_lt
      continuousAt_const (hs j)
  filter_upwards [he] with w hw
  intro a b
  unfold move
  split_ifs
  · simp
  · exact (hw b).le
  · rw [norm_sub_rev]; exact (hw a).le
  · exact hd a b

theorem partners (hn : 3 ≤ n) (hd : DiameterTwo z) (hm : Maximizes z)
    (hp : 0 < discriminant z) (i : Fin n) : ∃ j, ‖z i - z j‖ = 2 := by
  by_contra h
  have hs : ∀ j, ‖z i - z j‖ < 2 := fun j => (hd i j).lt_of_ne (fun he => h ⟨j,he⟩)
  let f (w : ℂ) := complexProd (move z i w)
  have he : move z i (z i) = z := by funext j; by_cases h : j=i <;> simp [move,h]
  have hf : Differentiable ℂ f := by
    have H (j : Fin n) : Differentiable ℂ (fun w => move z i w j) := by
      by_cases hj : j=i <;> simp [move,hj]
    unfold f complexProd
    fun_prop
  have hM : IsLocalMax (norm ∘ f) (z i) := by
    filter_upwards [free_move hd i hs] with w hw
    simpa only [Function.comp_apply,f,norm_complexProd,he] using hm (move z i w) hw
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr hf
  have hb : AnalyticOnNhd ℂ (fun _ : ℂ => f (z i)) Set.univ :=
    Complex.analyticOnNhd_univ_iff_differentiable.mpr (differentiable_const _)
  have hc := ha.eq_of_eventuallyEq hb
    (Complex.eventually_eq_of_isLocalMax_norm (Eventually.of_forall hf) hM)
  let j := shift i 1
  have hj : j ≠ i := by
    have hh := shift_ne i (by decide : 0<1) (by omega)
    rw [shift_zero] at hh
    exact Ne.symm hh
  have hz : f (z j) = 0 := collision (z:=move z i (z j)) hj (by simp [move,hj])
  have heq : f (z j) = f (z i) := congrFun hc (z j)
  rw [heq,show f (z i) = complexProd z by unfold f; rw [he]] at hz
  rw [← norm_complexProd,hz,norm_zero] at hp
  exact lt_irrefl _ hp

def Exposed (z : Fin n → ℂ) : Prop :=
  ∀ i, ∃ t : ℂ, ∀ j, j ≠ i → 0 < cross t (z j - z i)

theorem exposed_maximum (hn : 3 ≤ n) (hd : DiameterTwo z) (hm : Maximizes z)
    (hp : 0 < discriminant z) : Exposed z := by
  intro i
  obtain ⟨p,hp'⟩ := partners hn hd hm hp i
  refine ⟨Complex.I * (z i - z p),?_⟩
  intro j hj
  have hh : ‖z j - z p‖^2 ≤ ‖z i - z p‖^2 := by rw [hp']; gcongr; exact hd j p
  have h : 0 < ‖z j - z i‖^2 := pow_pos
    (norm_pos_iff.mpr (sub_ne_zero.mpr ((distinct_of_positive hp).ne hj))) _
  have E : 2*cross (Complex.I * (z i - z p)) (z j-z i) =
      ‖z i-z p‖^2 + ‖z j-z i‖^2 - ‖z j-z p‖^2 := by
    simp only [cross,Complex.sq_norm,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.sub_re,Complex.sub_im]
    ring
  linarith

end ShortChords
end

/-! ## Order -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

def dir (z : ℂ) : Angle := (z.arg : Angle)
def turn (u v : ℂ) : ℝ := (v/u).arg
theorem turn_dir {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) :
    (turn u v : Angle) = dir v - dir u :=
  Complex.arg_div_coe_angle hv hu
theorem cross_ne {u v : ℂ} (h : 0 < cross u v) : u ≠ 0 ∧ v ≠ 0 := by
  constructor <;> rintro rfl <;> simp [cross] at h
theorem cross_sin {u v : ℂ} {d : ℝ} (hd : (d : Angle) = dir v - dir u) :
    cross u v = ‖u‖ * ‖v‖ * sin d := by
  by_cases hu : u = 0
  · simp [hu,cross]
  by_cases hv : v = 0
  · simp [hv,cross]
  rw [← Angle.sin_coe,hd,dir,dir,← Angle.coe_sub,Angle.sin_coe,
    sin_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg hu,Complex.cos_arg hv]
  unfold cross
  field_simp
theorem between {u v : ℂ} {d : ℝ} (hd : (d : Angle) = dir v - dir u)
    (h : 0 < cross u v) (hl : -π ≤ d) (hr : d ≤ 2*π) : 0 < d ∧ d < π := by
  rw [cross_sin hd] at h
  have hs : 0 < sin d := pos_of_mul_pos_right h (by positivity)
  constructor
  · exact lt_of_not_ge fun hn => hs.not_ge (sin_nonpos_of_nonpos_of_neg_pi_le hn hl)
  · apply lt_of_not_ge
    intro hn
    have H := sin_nonpos_of_nonpos_of_neg_pi_le (show d-2*π ≤ 0 by linarith) (by linarith)
    rw [sin_sub_two_pi] at H
    exact hs.not_ge H
theorem turn_pos {u v : ℂ} (h : 0 < cross u v) : 0 < turn u v ∧ turn u v < π :=
  between (turn_dir (cross_ne h).1 (cross_ne h).2) h (Complex.neg_pi_lt_arg _).le
    ((Complex.arg_le_pi _).trans (by linarith [pi_pos]))

def orient (z : Fin n → ℂ) (i j k : Fin n) :=
  cross (z j-z i) (z k-z i)

theorem cycle_orient (z : Fin n → ℂ) (i j k : Fin n) :
    orient z i j k = orient z j k i := by
  simp only [orient,cross,Complex.sub_re,Complex.sub_im]
  ring

theorem det_swap (u v : ℂ) : cross u v = -cross v u := by unfold cross; ring
theorem det_identity (t u v w : ℂ) :
    cross t v * cross u w = cross t u * cross v w + cross t w * cross u v := by
  unfold cross
  ring

theorem exposed_no_line (hz : Exposed z) {i j k : Fin n} (hij : j ≠ i) (hik : k ≠ i)
    (hjk : j ≠ k) : orient z i j k ≠ 0 := by
  obtain ⟨t,ht⟩ := hz i
  have cmp (a b : Fin n) (ha : a ≠ i) (hab : b ≠ a) (he : orient z i a b = 0) :
      cross t (z b-z i) < cross t (z a-z i) := by
    obtain ⟨s,hs⟩ := hz a
    have H₁ : 0 < cross s (z a-z i) * (-1) := by
      convert hs i (Ne.symm ha) using 1
      simp only [cross,Complex.sub_re,Complex.sub_im]
      ring
    have H₂ : cross s (z a-z i) < cross s (z b-z i) := by
      apply sub_pos.mp
      convert hs b hab using 1
      simp only [cross,Complex.sub_re,Complex.sub_im]
      ring
    apply lt_of_mul_lt_mul_right _ H₁.le
    have h := det_identity t s (z a-z i) (z b-z i)
    unfold orient at he
    rw [he,mul_zero] at h
    linarith only [h,mul_lt_mul_of_pos_left H₂ (ht a ha)]
  intro h
  have h' : orient z i k j = 0 := by unfold orient at *; rw [det_swap,h,neg_zero]
  exact (cmp j k hij (Ne.symm hjk) h).asymm (cmp k j hik hjk h')

theorem order_rays {t u v : ℂ} (hu : 0 < cross t u) (hv : 0 < cross t v)
    (h : turn t u ≤ turn t v) : 0 ≤ cross u v := by
  have E : ((turn t v - turn t u : ℝ) : Angle) = dir v - dir u := by
    rw [Angle.coe_sub,turn_dir (cross_ne hu).1 (cross_ne hv).2,
      turn_dir (cross_ne hu).1 (cross_ne hu).2,sub_sub_sub_cancel_right]
  rw [cross_sin E]
  have h₁ := turn_pos hu
  have h₂ := turn_pos hv
  exact mul_nonneg (by positivity) (sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))

theorem cyclic_of_triples (hz : Function.Injective z)
    (h : ∀ i j k : Fin n, i<j → j<k → 0 < orient z i j k) : Counterclockwise z := by
  refine ⟨hz,?_⟩
  intro i j hji hj
  change 0 < orient z i (shift i 1) j
  have ha : j.val ≠ i.val := fun he => hji (Fin.ext he)
  have hb : j.val ≠ (shift i 1).val := fun he => hj (Fin.ext he)
  by_cases hn : i.val+1<n
  · have hs : (shift i 1).val = i.val+1 := Nat.mod_eq_of_lt hn
    by_cases hlt : j < i
    · rw [← cycle_orient]
      exact h j i _ hlt (by omega)
    · exact h i _ j (by omega) (by omega)
  · have hs : (shift i 1).val = 0 := by simp [shift,show i.val+1=n by omega]
    rw [cycle_orient]
    exact h _ j i (by omega) (by omega)

theorem can_order (hn : 0 < n) (hz : Function.Injective z) (he : Exposed z) :
    ∃ σ : Equiv.Perm (Fin n), Counterclockwise (z ∘ σ) := by
  let o : Fin n := ⟨0,hn⟩
  obtain ⟨t,ht⟩ := he o
  let f (i : Fin n) := turn t (z i-z o)
  let σ := Tuple.sort f
  have hs : Monotone (f ∘ σ) := Tuple.monotone_sort f
  have hmin (i : Fin n) (hi : i ≠ o) : σ i ≠ o := by
    intro H
    have H' : σ o ≠ o := fun e => hi (σ.injective (H.trans e.symm))
    have hl := (turn_pos (ht _ H')).1
    have hu : f (σ o) ≤ f (σ i) := hs (show o ≤ i from Nat.zero_le _)
    rw [H,show f o = 0 by simp [f,turn]] at hu
    exact hl.not_ge hu
  have pair (i j : Fin n) (hi : i ≠ o) (hij : i < j) : 0 < orient z o (σ i) (σ j) := by
    have hi' := hmin i hi
    have hj' := hmin j (by have : o ≤ i := Nat.zero_le _; exact (lt_of_le_of_lt this hij).ne')
    refine lt_of_le_of_ne (order_rays (ht _ hi') (ht _ hj') (hs hij.le)) ?_
    exact Ne.symm (exposed_no_line he hi' hj' (σ.injective.ne hij.ne))
  refine ⟨σ,cyclic_of_triples (hz.comp σ.injective) ?_⟩
  intro i j k hij hjk
  change 0 < orient z (σ i) (σ j) (σ k)
  have ho : o ≤ i := Nat.zero_le _
  have hj : j ≠ o := (lt_of_le_of_lt ho hij).ne'
  by_cases hi : σ i = o
  · rw [hi]
    exact pair j k hj hjk
  have hi' : i ≠ o := by
    intro H
    have hu : f (σ i) ≤ f (σ (σ.symm o)) := hs (show i ≤ σ.symm o by rw [H]; exact Nat.zero_le _)
    rw [Equiv.apply_symm_apply,show f o = 0 by simp [f,turn]] at hu
    exact (turn_pos (ht _ hi)).1.not_ge hu
  have h₁ := pair i j hi' hij
  have h₂ := pair j k hj hjk
  rw [← cycle_orient] at h₁
  rw [cycle_orient] at h₂
  rw [cycle_orient]
  obtain ⟨s,hs'⟩ := he (σ j)
  apply pos_of_mul_pos_right _ (hs' o (Ne.symm (hmin j hj))).le
  unfold orient at *
  rw [det_identity]
  exact add_pos (mul_pos (hs' _ (σ.injective.ne hjk.ne')) h₁)
    (mul_pos (hs' _ (σ.injective.ne hij.ne)) h₂)

end ShortChords
end

/-! ## Reduction -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- Logarithmic core in cyclic order. -/
def PolygonLog : Prop :=
  ∀ {n m : ℕ} {z : Fin n → ℂ}, 1 ≤ m → n = 2*m+1 →
    Counterclockwise z → DiameterTwo z →
    let X := ratios z (reference n m)
    let L := ∑ a ∈ Ico 1 (m+1), logs X a
    L ≤ 0 ∧ (L = 0 ↔ ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → X i k = 1)

theorem polygon_product (key : PolygonLog) {m : ℕ} (hm : 1 ≤ m) (hn : n = 2*m+1)
    (hz : Counterclockwise z) (hd : DiameterTwo z) :
    let M := (n:ℝ)^n / (cos (π/(2*(n:ℝ))))^(n*(n-1))
    discriminant z ≤ M ∧ (discriminant z = M ↔
      ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 →
        chord z i k = 2 * reference n m * sn ((n:ℝ)/4) k) := by
  have hR := radius_pos hm hn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hM : 0 < model n (reference n m) := by unfold model; positivity
  have hD := discriminant_pos hz.1
  obtain ⟨hl,he⟩ := key hm hn hz hd
  have hrow := log_ratio hR hn hz.1
  rw [log_div hD.ne' hM.ne'] at hrow
  dsimp only
  rw [← model_formula hn]
  refine ⟨(log_le_log_iff hD hM).mp (by linarith),?_⟩
  have heq : discriminant z = model n (reference n m) ↔
      (∑ k ∈ Ico 1 (m+1), logs (ratios z (reference n m)) k) = 0 := by
    constructor
    · intro h
      rw [h] at hrow
      linarith
    · intro h
      exact log_injOn_pos (Set.mem_Ioi.mpr hD) (Set.mem_Ioi.mpr hM) (by linarith)
  rw [heq,he]
  refine forall_congr' fun i => forall_congr' fun k => forall_congr' fun hk =>
    forall_congr' fun hkn => ?_
  exact ratio_eq hR i hk (by omega)

theorem full_odd_of_log (key : PolygonLog) : FullOdd := by
  intro n z hn ho hd
  obtain ⟨m,he⟩ := ho
  have hm : 1 ≤ m := by omega
  let M := (n:ℝ)^n / (cos (π/(2*(n:ℝ))))^(n*(n-1))
  have hM : 0 < M := by
    have hr := radius_pos hm he
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
    rw [show M = model n (reference n m) from (model_formula he).symm]
    unfold model
    positivity
  have sharp (x : Fin n → ℂ) (hx : DiameterTwo x) (hmax : Maximizes x)
      (hp : 0 < discriminant x) :
      discriminant x ≤ M ∧ (discriminant x = M → RegularOdd x) := by
    obtain ⟨σ,hσ⟩ := can_order (by omega) (distinct_of_positive hp) (exposed_maximum hn hx hmax hp)
    have hdiam : DiameterTwo (x ∘ σ) := fun i j => hx (σ i) (σ j)
    obtain ⟨bound,rigid⟩ := polygon_product key hm he hσ hdiam
    rw [discriminant_perm] at bound rigid
    refine ⟨bound,fun e => ⟨σ,?_⟩⟩
    rw [show n/2=m by omega]
    have h := rigid.mp e
    rw [show n/2=m by omega] at h
    exact h
  have bound (y : Fin n → ℂ) (hy : DiameterTwo y) : discriminant y ≤ M := by
    obtain ⟨x,hx,maximal⟩ := exists_maximum (show 0<n by omega)
    have h := maximal y hy
    by_cases hp : 0 < discriminant x
    · exact h.trans (sharp x hx maximal hp).1
    · exact h.trans ((not_lt.mp hp).trans hM.le)
  refine ⟨bound z hd,?_,regular_product hm he⟩
  intro h
  have hmax : Maximizes z := fun y hy => (bound y hy).trans_eq h.symm
  exact (sharp z hd hmax (by rw [h]; exact hM)).2 h

end ShortChords
end

/-! ## Phase -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

open scoped ComplexConjugate
def unit (v : ℂ) : ℂ := v / (‖v‖:ℂ)
def dot (u v : ℂ) := (u * conj v).re
theorem dot_unit (v : ℂ) : dot v (unit v) = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv,dot]
  have h : (‖v‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
  unfold dot unit
  rw [map_div₀, Complex.conj_ofReal, ← mul_div_assoc,Complex.mul_conj']
  rw [show (‖v‖:ℂ)^2 / (‖v‖:ℂ) = (‖v‖:ℂ) by field_simp,Complex.ofReal_re]
theorem dot_norm (u v : ℂ) : dot u v ≤ ‖u‖ * ‖v‖ := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, RCLike.norm_conj]

theorem norm_pair {u v : ℂ} {d : ℝ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : (d : Angle) = dir v - dir u) (h : 0 < d ∧ d < π) :
    ‖unit u + unit v‖ ≤ 2*cos (d/2) := by
  have hc : 0 ≤ cos (d/2) := cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have E : cos d = cos v.arg * cos u.arg + sin v.arg * sin u.arg := by
    rw [← Angle.cos_coe,hd,dir,dir,← Angle.coe_sub,Angle.cos_coe,cos_sub]
  have F : cos d = 2*cos (d/2)^2-1 := by
    simpa only [show 2*(d/2)=d by ring] using cos_two_mul (d/2)
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.add_im,unit,unit,
    Complex.div_ofReal_re, Complex.div_ofReal_re, Complex.div_ofReal_im,Complex.div_ofReal_im,
    ← Complex.cos_arg hu,← Complex.cos_arg hv,← Complex.sin_arg,← Complex.sin_arg]
  nlinarith only [E,F,sin_sq_add_cos_sq u.arg,sin_sq_add_cos_sq v.arg]

theorem left_of_side (hz : Counterclockwise z) (i : Fin n) {d : ℕ} (hd : 1 < d) (hdn : d < n) :
    0 < cross (vec z i 1) (vec z i d) := by
  have h := shift_ne i (show 0 < d by omega) hdn
  rw [shift_zero] at h
  exact hz.2 i (shift i d) (Ne.symm h) (Ne.symm (shift_ne i hd hdn))

theorem fan_step (hz : Counterclockwise z) (i : Fin n) {d : ℕ}
    (hd : 1 ≤ d) (hdn : d+1 < n) : 0 < cross (vec z i d) (vec z i (d+1)) := by
  have ha := shift_ne i (show 0 < d by omega) (by omega)
  have hb := shift_ne i (show 0 < d+1 by omega) hdn
  rw [shift_zero] at ha hb
  have h := hz.2 (shift i d) i ha (by rw [shift_shift]; exact hb)
  rw [shift_shift] at h
  convert h using 1
  simp only [vec,cross,Complex.sub_re,Complex.sub_im]
  ring

def fan (z : Fin n → ℂ) (i : Fin n) (d : ℕ) := turn (vec z i 1) (vec z i d)

theorem fan_spec (hz : Counterclockwise z) (i : Fin n) {d : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    0 ≤ fan z i d ∧ fan z i d < π ∧ (fan z i d : Angle) = dir (vec z i d) - dir (vec z i 1) := by
  refine ⟨?_,?_,turn_dir (vec_ne hz i le_rfl (by omega)) (vec_ne hz i hd hdn)⟩
  all_goals
    rcases eq_or_lt_of_le hd with rfl | hl
    · simp [fan,turn,div_self (vec_ne hz i le_rfl hdn),pi_pos]
    · have h := turn_pos (left_of_side hz i hl hdn)
      first | exact h.1.le | exact h.2

theorem side_step (hz : Counterclockwise z) (i : Fin n) (hn : 2 < n) :
    0 < cross (vec z i 1) (vec z (shift i 1) 1) := by
  convert left_of_side hz i (show 1 < 2 by omega) hn using 1
  simp only [vec,cross,shift_shift,Complex.sub_re,Complex.sub_im,one_add_one_eq_two]
  ring

theorem fan_increases (hz : Counterclockwise z) (i : Fin n) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hb : b < n) : fan z i a < fan z i b := by
  have inc (j : ℕ) (hj : 1 ≤ j) (hjn : j+1<n) : fan z i j < fan z i (j+1) := by
    obtain ⟨h₁,h₂,h₃⟩ := fan_spec hz i hj (by omega)
    obtain ⟨h₄,h₅,h₆⟩ := fan_spec hz i (by omega) hjn
    have H := between (d:=fan z i (j+1)-fan z i j)
      (by rw [Angle.coe_sub,h₃,h₆,sub_sub_sub_cancel_right])
      (fan_step hz i hj hjn) (by linarith) (by linarith)
    exact sub_pos.mp H.1
  induction b, hab using Nat.le_induction with
  | base => exact inc a ha hb
  | succ b h ih => exact (ih (by omega)).trans (inc b (by omega) hb)

theorem fan_left (hz : Counterclockwise z) (i : Fin n) {a b : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hb : b < n) :
    0 < cross (vec z i a) (vec z i b) := by
  obtain ⟨hl,_,h₁⟩ := fan_spec hz i ha (by omega)
  obtain ⟨_,hr,h₂⟩ := fan_spec hz i (by omega) hb
  have hh : ((fan z i b - fan z i a : ℝ) : Angle) = dir (vec z i b) - dir (vec z i a) := by
    rw [Angle.coe_sub,h₁,h₂,sub_sub_sub_cancel_right]
  rw [cross_sin hh]
  exact mul_pos (mul_pos (norm_pos_iff.mpr (vec_ne hz i ha (by omega)))
    (norm_pos_iff.mpr (vec_ne hz i (by omega) hb)))
    (sin_pos_of_pos_of_lt_pi (sub_pos.mpr (fan_increases hz i ha hab hb)) (by linarith))

theorem interlaced (hz : Counterclockwise z) (i : Fin n) {k b : ℕ}
    (hb : 1 ≤ b) (hbk : b < k) (hn : k+b < n) :
    0 < cross (vec z i k) (vec z (shift i b) k) := by
  have h := add_pos (fan_left hz i (show 1 ≤ k by omega) (by omega) hn)
    (fan_left hz i hb hbk (by omega))
  convert h using 1
  simp only [vec,cross,shift_shift,Complex.sub_re,Complex.sub_im,show b+k=k+b by omega]
  ring

variable [NeZero n]
theorem from_zero (i : Fin n) : shift (0:Fin n) i.val = i := by
  apply Fin.ext
  simp [shift,Nat.mod_eq_of_lt i.isLt]
def ray (z : Fin n → ℂ) (i : Fin n) := vec z 0 i.val
def bend (z : Fin n → ℂ) (i : Fin n) := turn (ray z i) (vec z i 1)
def sideArg (z : Fin n → ℂ) (i : Fin n) :=
  (vec z 0 1).arg + fan z 0 i.val + bend z i

theorem bend_bounds (hz : Counterclockwise z) (i : Fin n) (hi : 1 ≤ i.val) :
    0 ≤ bend z i ∧ bend z i ≤ π := by
  refine ⟨?_,Complex.arg_le_pi _⟩
  have hn := i.isLt
  by_cases he : i.val+1 < n
  · have hh := fan_step hz (0:Fin n) hi he
    have H : 0 < cross (ray z i) (vec z i 1) := by
      convert hh using 1
      simp only [ray,vec,← shift_shift,from_zero]
      simp only [cross,Complex.sub_re,Complex.sub_im]
      ring
    exact (turn_pos H).1.le
  · have hlast : shift i 1 = 0 := by
      apply Fin.ext
      simp [shift,show i.val+1=n by omega]
    have h : vec z i 1 = - ray z i := by rw [ray,vec,vec,from_zero,hlast,neg_sub]
    have hr : ray z i ≠ 0 := vec_ne hz 0 hi hn
    rw [bend,turn,h,neg_div,div_self hr,Complex.arg_neg_one]
    exact pi_pos.le

theorem side_zero (z : Fin n → ℂ) : sideArg z 0 = (vec z 0 1).arg := by
  simp [sideArg,bend,ray,fan,turn,vec,shift_zero]
theorem side_dir (hz : Counterclockwise z) (i : Fin n) :
    (sideArg z i : Angle) = dir (vec z i 1) := by
  by_cases h : i = 0
  · rw [h,side_zero]; rfl
  have hi : 1 ≤ i.val := by
    have : i.val ≠ 0 := fun he => h (Fin.ext he)
    omega
  have h₁ := (fan_spec hz 0 hi i.isLt).2.2
  have h₂ : (bend z i : Angle) = dir (vec z i 1) - dir (vec z 0 i.val) :=
    turn_dir (vec_ne hz 0 hi i.isLt) (vec_ne hz i le_rfl (by omega))
  rw [sideArg,Angle.coe_add,Angle.coe_add,h₁,h₂]
  unfold dir
  abel

def wrap (i : Fin n) := if i.val+1=n then 2*π else 0
def advance (f : Fin n → ℝ) (i : Fin n) := f (shift i 1) - f i + wrap i
omit [NeZero n] in
theorem advance_dir (f : Fin n → ℝ) (i : Fin n) :
    (advance f i : Angle) = (f (shift i 1) : Angle) - (f i : Angle) := by
  have h : (wrap i : Angle) = 0 := by
    unfold wrap
    split
    · exact Angle.coe_two_pi
    · rfl
  rw [advance,Angle.coe_add,Angle.coe_sub,h,add_zero]

theorem side_turns (hz : Counterclockwise z) (hn : 2 < n) (i : Fin n) :
    0 < advance (sideArg z) i ∧ advance (sideArg z) i < π := by
  have h : (advance (sideArg z) i : Angle) = dir (vec z (shift i 1) 1) - dir (vec z i 1) := by
    rw [advance_dir,side_dir hz,side_dir hz]
  suffices B : -π ≤ advance (sideArg z) i ∧ advance (sideArg z) i ≤ 2*π from
    between h (side_step hz i hn) B.1 B.2
  have hi := i.isLt
  have hb (j : Fin n) (hj : 1 ≤ j.val) :
      (vec z 0 1).arg + fan z 0 j.val ≤ sideArg z j ∧
        sideArg z j ≤ (vec z 0 1).arg + fan z 0 j.val + π :=
    ⟨le_add_of_nonneg_right (bend_bounds hz j hj).1,add_le_add_right (bend_bounds hz j hj).2 _⟩
  unfold advance wrap
  split
  next he =>
    have hlast : shift i 1 = 0 := by apply Fin.ext; simp [shift,he]
    rw [hlast,side_zero]
    have H := hb i (by omega)
    have h₁ := fan_spec hz 0 (show 1 ≤ i.val by omega) hi
    constructor <;> linarith [pi_pos]
  next he =>
    have hs : (shift i 1).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
    have H := hb (shift i 1) (by omega)
    have h₁ := fan_spec hz 0 (show 1 ≤ (shift i 1).val by omega) (shift i 1).isLt
    by_cases hz0 : i = 0
    · rw [show sideArg z i = (vec z 0 1).arg by rw [hz0,side_zero]]
      constructor <;> linarith [pi_pos]
    · have h₀ : i.val ≠ 0 := fun ee => hz0 (Fin.ext ee)
      have h₂ := hb i (by omega)
      have h₃ := fan_spec hz 0 (show 1 ≤ i.val by omega) hi
      have h₄ := fan_increases hz 0 (show 1 ≤ i.val by omega)
        (by omega) (shift i 1).isLt
      constructor <;> linarith [pi_pos]

theorem sum_advance (f : Fin n → ℝ) : ∑ i, advance f i = 2*π := by
  let j : Fin n := ⟨n-1, by have := NeZero.pos n; omega⟩
  have hw (i : Fin n) : wrap i = if j = i then 2*π else 0 := by
    have H : i.val+1=n ↔ j=i := by rw [Fin.ext_iff]; dsimp [j]; omega
    simp only [wrap,H]
  simp only [advance,sum_add_distrib,sum_sub_distrib,sum_shift,sub_self,zero_add,hw]
  simp

end ShortChords
end

/-! ## Width -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

def difference (f : Fin n → ℝ) (i : Fin n) := f (shift i 1) - f i
def variation (f : Fin n → ℝ) := ∑ i, |difference f i|

variable [NeZero n]

theorem total_zero (f : Fin n → ℝ) : ∑ i, difference f i = 0 := by
  simp only [difference,sum_sub_distrib,sum_shift,sub_self]

theorem interval_diff (f : Fin n → ℝ) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
    ∑ i ∈ univ.filter (fun i : Fin n => a ≤ i.val ∧ i.val < b), difference f i =
      f (shift 0 b) - f (shift 0 a) := by
  rw [← sum_Ico_sub (fun k => f (shift 0 k)) hab]
  symm
  refine sum_bij (fun k _ => shift (0:Fin n) k) ?_ ?_ ?_ ?_
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    simp [shift,Nat.mod_eq_of_lt (by omega : k<n),hl,hu]
  · intro k hk j hj he
    have H := congrArg Fin.val he
    simp only [mem_Ico] at hk hj
    simpa [shift,Nat.mod_eq_of_lt (by omega : k<n),Nat.mod_eq_of_lt (by omega : j<n)] using H
  · intro i hi
    exact ⟨i.val,mem_Ico.mpr (mem_filter.mp hi).2,from_zero i⟩
  · intro k _
    rw [difference,shift_shift]

theorem variation_lower (f : Fin n → ℝ) (i j : Fin n) :
    2 * |f i - f j| ≤ variation f := by
  suffices H : ∀ a b : Fin n, a ≤ b → 2 * |f b - f a| ≤ variation f by
    rcases le_total j i with h|h
    · exact H j i h
    · rw [abs_sub_comm]; exact H i j h
  intro a b hab
  let S := univ.filter (fun i : Fin n => a.val ≤ i.val ∧ i.val < b.val)
  have he : ∑ i ∈ S, difference f i = f b - f a := by
    unfold S
    rw [interval_diff f (show a.val ≤ b.val from hab) b.isLt.le,from_zero,from_zero]
  have hc : ∑ i ∈ Sᶜ, difference f i = -(f b - f a) := by
    have h := sum_add_sum_compl S (difference f)
    rw [total_zero,he] at h
    linarith
  have H := add_le_add (abs_sum_le_sum_abs (difference f) S)
    (abs_sum_le_sum_abs (difference f) Sᶜ)
  rw [he,hc,abs_neg,sum_add_sum_compl,← two_mul] at H
  exact H

theorem variation_upper (f : Fin n → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hwidth : ∀ i j, f i - f j ≤ D)
    (hblock : ∀ a b c, a ≤ b → b ≤ c → difference f a < 0 → difference f c < 0 →
      difference f b < 0) : variation f ≤ 2*D := by
  let S := univ.filter (fun i => difference f i < 0)
  have hsum : variation f = -2 * (∑ i ∈ S, difference f i) := by
    have hs (i : Fin n) : |difference f i| =
        difference f i - 2 * (if difference f i < 0 then difference f i else 0) := by
      split
      next h => rw [abs_of_neg h]; ring
      next h => rw [abs_of_nonneg (not_lt.mp h)]; ring
    simp only [variation,hs,sum_sub_distrib,total_zero,← mul_sum,← sum_filter,S]
    ring
  rw [hsum]
  rcases S.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]; linarith
  let a := S.min' h
  let c := S.max' h
  have ha : a ∈ S := S.min'_mem h
  have hc : c ∈ S := S.max'_mem h
  have hac : a ≤ c := S.min'_le c hc
  have he : S = univ.filter (fun i : Fin n => a.val ≤ i.val ∧ i.val < c.val+1) := by
    ext i
    constructor
    · intro hi
      have hl : a ≤ i := S.min'_le i hi
      have hu : i ≤ c := S.le_max' i hi
      exact mem_filter.mpr ⟨mem_univ _,hl,by omega⟩
    · intro hi
      obtain ⟨hl,hu⟩ := (mem_filter.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,hblock a i c hl (by omega)
        (mem_filter.mp ha).2 (mem_filter.mp hc).2⟩
  rw [he,interval_diff f (by omega) (by omega)]
  linarith [hwidth (shift 0 a.val) (shift 0 (c.val+1))]

theorem ordered_sides (hz : Counterclockwise z) (hn : 2 < n) :
    Monotone (sideArg z) ∧ ∀ i, sideArg z i ≤ sideArg z 0 + 2*π := by
  have H (a b : Fin n) (he : a.val+1=b.val) : sideArg z a ≤ sideArg z b := by
    have hh := (side_turns hz hn a).1
    have hs : shift a 1 = b := by
      apply Fin.ext
      simp only [shift,he,Nat.mod_eq_of_lt b.isLt]
    rw [advance,hs,wrap,if_neg (by omega)] at hh
    linarith
  have hm : Monotone (sideArg z) := by
    intro i j hij
    suffices ∀ k : ℕ, ∀ h : k < n, i.val ≤ k → sideArg z i ≤ sideArg z ⟨k,h⟩ from
      this j.val j.isLt hij
    intro k h hle
    induction k,hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih =>
      exact (ih (by omega)).trans (H _ _ rfl)
  refine ⟨hm, fun i => ?_⟩
  let j : Fin n := ⟨n-1,by omega⟩
  have he : j.val+1=n := by dsimp [j]; omega
  have hs : shift j 1 = 0 := by apply Fin.ext; simp [shift,he]
  have hh := (side_turns hz hn j).1
  rw [advance,hs,wrap,if_pos he] at hh
  exact (hm (show i ≤ j by omega)).trans (by linarith)

omit [NeZero n] in
theorem dot_cos {u v : ℂ} {d : ℝ} (hd : (d : Angle) = dir u - dir v) :
    dot u v = ‖u‖ * ‖v‖ * cos d := by
  by_cases hu : u = 0
  · simp [hu,dot]
  by_cases hv : v = 0
  · simp [hv,dot]
  rw [← Angle.cos_coe,hd,dir,dir,← Angle.coe_sub,Angle.cos_coe,
    cos_sub,Complex.sin_arg,Complex.sin_arg,Complex.cos_arg hu,Complex.cos_arg hv]
  simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  field_simp
  ring

omit [NeZero n] in
theorem dot_diff (x y v : ℂ) : dot (x-y) v = dot x v - dot y v := by
  simp only [dot,sub_mul,Complex.sub_re]

omit [NeZero n] in
theorem negative_cos {d : ℝ} (h : cos d < 0) (hl : -(π/2) ≤ d) (hu : d ≤ 2*π+π/2) :
    π/2 < d ∧ d < π+π/2 := by
  constructor
  · exact lt_of_not_ge (fun hn => h.not_ge (cos_nonneg_of_mem_Icc ⟨hl,hn⟩))
  · apply lt_of_not_ge
    intro hn
    rw [← cos_sub_two_pi] at h
    exact h.not_ge (cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)

theorem signs (hz : Counterclockwise z) (hn : 2 < n) {v : ℂ} (hv : v ≠ 0)
    (hfirst : 0 ≤ dot (vec z 0 1) v) (a b c : Fin n) (ha : a ≤ b) (hb : b ≤ c)
    (hl : dot (vec z a 1) v < 0) (hr : dot (vec z c 1) v < 0) :
    dot (vec z b 1) v < 0 := by
  let t := sideArg z 0 + turn (vec z 0 1) v
  have ht : (t : Angle) = dir v := by
    unfold t
    rw [Angle.coe_add,side_dir hz,turn_dir (vec_ne hz _ le_rfl (by omega)) hv,add_sub_cancel]
  have ht' : |turn (vec z 0 1) v| ≤ π/2 := by
    apply Complex.abs_arg_le_pi_div_two_iff.mpr
    rw [Complex.div_re,← add_div]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    simp only [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im] at hfirst
    linarith
  obtain ⟨hm,hh⟩ := ordered_sides hz hn
  have hd (i : Fin n) : dot (vec z i 1) v = ‖vec z i 1‖ * ‖v‖ * cos (sideArg z i - t) :=
    dot_cos (by rw [Angle.coe_sub,side_dir hz,ht])
  have neg (i : Fin n) (h : dot (vec z i 1) v < 0) :
      π/2 < sideArg z i - t ∧ sideArg z i - t < π+π/2 := by
    rw [hd] at h
    have h₀ := hm (show (0:Fin n) ≤ i from Nat.zero_le _)
    obtain ⟨h₁,h₂⟩ := abs_le.mp ht'
    apply negative_cos (neg_of_mul_neg_right h (by positivity))
    all_goals unfold t; linarith [hh i]
  rw [hd]
  exact mul_neg_of_pos_of_neg (mul_pos (norm_pos_iff.mpr (vec_ne hz b le_rfl (by omega)))
    (norm_pos_iff.mpr hv)) (cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [(neg a hl).1,hm ha]) (by linarith [(neg c hr).2,hm hb]))

theorem width_one (hz : Counterclockwise z) (hn : 2 < n) (hd : DiameterTwo z)
    (v : ℂ) (hv : v ≠ 0) (hfirst : 0 ≤ dot (vec z 0 1) v) :
    ∑ i, |dot (vec z i 1) v| ≤ 4*‖v‖ := by
  let f (i : Fin n) := dot (z i) v
  have he (i : Fin n) : difference f i = dot (vec z i 1) v :=
    (dot_diff _ _ _).symm
  have W : ∀ i j, f i - f j ≤ 2*‖v‖ := by
    intro i j
    unfold f
    rw [← dot_diff]
    exact (dot_norm _ _).trans (mul_le_mul_of_nonneg_right (hd i j) (norm_nonneg _))
  have B := variation_upper f (2*‖v‖) (by positivity) W (by
    simp_rw [he]
    exact signs hz hn hv hfirst)
  simp only [variation,he] at B
  linarith

omit [NeZero n] in
theorem width (hz : Counterclockwise z) (hn : 2 < n) (hd : DiameterTwo z)
    (v : ℂ) : ∑ i, |dot (vec z i 1) v| ≤ 4*‖v‖ := by
  haveI : NeZero n := ⟨by omega⟩
  by_cases hv : v=0
  · simp [hv,dot]
  rcases le_total 0 (dot (vec z 0 1) v) with h|h
  · exact width_one hz hn hd v hv h
  · have he (u : ℂ) : dot u (-v) = - dot u v := by rw [dot,dot,map_neg,mul_neg,Complex.neg_re]
    have H := width_one hz hn hd (-v) (neg_ne_zero.mpr hv) (by rw [he]; exact neg_nonneg.mpr h)
    simpa only [he,abs_neg,norm_neg] using H

end ShortChords
end

/-! ## Perimeter -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-! Compare the given polygon with the polygon formed by its unit
side directions and their negatives. This proof uses finite sums only. -/
theorem sin_tangent {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) π) (hy : y ∈ Set.Icc (0:ℝ) π) :
    sin x ≤ sin y + (x-y)*cos y := by
  have H := strictConcaveOn_sin_Icc.concaveOn
  rcases lt_trichotomy y x with h|h|h
  · have hh := H.slope_le_of_hasDerivAt hy hx h (hasDerivAt_sin y)
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · simp [h]
  · have hh := H.le_slope_of_hasDerivAt hx hy h (hasDerivAt_sin y)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith

theorem unit_distance {u v : ℂ} {d : ℝ} (hu : ‖u‖=1) (hv : ‖v‖=1)
    (hd : (d : Angle) = dir u - dir v) (hh : d/2 ∈ Set.Icc (0:ℝ) π) :
    ‖u-v‖ = 2*sin (d/2) := by
  have hc := dot_cos hd
  rw [hu,hv,one_mul,one_mul] at hc
  have E : ‖u-v‖^2 = ‖u‖^2 + ‖v‖^2 - 2*dot u v := by
    simp only [Complex.sq_norm,Complex.normSq_apply,dot,Complex.mul_re,Complex.sub_re,
      Complex.sub_im,Complex.conj_re,Complex.conj_im]
    ring
  have F : cos d = cos (d/2)^2 - sin (d/2)^2 := by
    simpa only [show 2*(d/2)=d by ring] using cos_two_mul' (d/2)
  have ss := sin_nonneg_of_nonneg_of_le_pi hh.1 hh.2
  rw [hu,hv,hc,F] at E
  nlinarith only [E,sin_sq_add_cos_sq (d/2),norm_nonneg (u-v),ss]

theorem circle_perimeter (hn : 0 < n) (hu : ∀ i, ‖z i‖ = 1)
    (hs : Monotone (fun i => (z i).arg)) : perimeter z ≤ 2*n*sin (π/n) := by
  haveI : NeZero n := ⟨hn.ne'⟩
  let f (i : Fin n) := (z i).arg
  have hb (i : Fin n) : advance f i / 2 ∈ Set.Icc (0:ℝ) π := by
    have H (j : Fin n) : -π < f j ∧ f j ≤ π := Complex.arg_mem_Ioc _
    unfold advance wrap
    split
    next he =>
      have h : shift i 1 = 0 := by apply Fin.ext; simp [shift,he]
      rw [h]
      have h' : f 0 ≤ f i := hs (show (0:Fin n) ≤ i from Nat.zero_le _)
      constructor <;> linarith [H i,H 0]
    next he =>
      have hh : (shift i 1).val = i.val+1 := Nat.mod_eq_of_lt (by omega)
      have h' : f i ≤ f (shift i 1) := hs (by omega : i ≤ shift i 1)
      constructor <;> linarith [H i,H (shift i 1)]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h0 : (0:ℝ) < n := by linarith
  have ht : π/n ∈ Set.Icc (0:ℝ) π :=
    ⟨by positivity,by rw [div_le_iff₀ h0]; nlinarith [pi_pos]⟩
  have ht' : ∑ i, (advance f i/2 - π/n) = 0 := by
    simp only [div_eq_mul_inv,sum_sub_distrib,← sum_mul,sum_advance,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
    ring
  calc
    _ ≤ ∑ i, 2 * (sin (π/n) + (advance f i/2 - π/n)*cos (π/n)) := by
      refine sum_le_sum fun i _ => ?_
      rw [chord,unit_distance (hu _) (hu _) (advance_dir f i) (hb i)]
      exact mul_le_mul_of_nonneg_left (sin_tangent (hb i) ht) (by norm_num)
    _ = _ := by
      rw [← mul_sum,sum_add_distrib,← sum_mul,ht',sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      ring

theorem direction_polygon (hn : 2 < n) (hz : Counterclockwise z) :
    ∃ b : Fin (n+n) → ℂ, perimeter b ≤ 2*((n+n:ℕ):ℝ)*sin (π/((n+n:ℕ):ℝ)) ∧
      ∀ i : Fin n, ∃ j k, b j = unit (vec z i 1) ∧ b k = -unit (vec z i 1) := by
  let e (i : Fin n) := unit (vec z i 1)
  have he (i : Fin n) : ‖e i‖ = 1 := by
    have h := vec_ne hz i le_rfl (by omega)
    unfold e
    rw [unit,norm_div,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr h)]
  let d := Fin.append e (fun i => -e i)
  have hd (j : Fin (n+n)) : ‖d j‖ = 1 := by
    refine Fin.addCases (m:=n) (n:=n) (motive:=fun j => ‖d j‖=1) ?_ ?_ j
    · intro i; simp only [d,Fin.append_left,he]
    · intro i; simp only [d,Fin.append_right,norm_neg,he]
  let σ := Tuple.sort (fun i => (d i).arg)
  refine ⟨d ∘ σ,circle_perimeter (by omega) (fun i => hd (σ i))
    (Tuple.monotone_sort (fun i => (d i).arg)),?_⟩
  intro i
  refine ⟨σ.symm (Fin.castAdd n i),σ.symm (Fin.natAdd n i),?_⟩
  simp only [Function.comp_apply,Equiv.apply_symm_apply,d,Fin.append_left,Fin.append_right,e,
    and_self]

theorem dot_right_diff (u v w : ℂ) : dot u (v-w) = dot u v - dot u w := by
  simp only [dot,map_sub,mul_sub,Complex.sub_re]

theorem finite_perimeter (hz : Counterclockwise z) (hn : 2 < n) (hd : DiameterTwo z) :
    perimeter z ≤ 4*(n:ℝ)*sin (π/(2*(n:ℝ))) := by
  obtain ⟨b,hb,he⟩ := direction_polygon hn hz
  haveI : NeZero (n+n) := ⟨by omega⟩
  have row (i : Fin n) :
      4 * chord z i 1 ≤ ∑ j, |dot (vec z i 1) (vec b j 1)| := by
    obtain ⟨j,k,hj,hk⟩ := he i
    have h := variation_lower (fun l => dot (vec z i 1) (b l)) j k
    simp only [variation,difference,← dot_right_diff] at h
    have hi : dot (vec z i 1) (b j - b k) = 2*‖vec z i 1‖ := by
      rw [hj,hk,dot_right_diff,dot_unit]
      have h' (x : ℂ) : dot x (-unit x) = -‖x‖ := by
        rw [dot,map_neg,mul_neg,Complex.neg_re,← dot_unit x]
        rfl
      rw [h']
      ring
    rw [hi,abs_of_nonneg (by positivity),← mul_assoc,show (2:ℝ)*2=4 by norm_num] at h
    exact h
  have H := sum_le_sum (s:=univ) (fun i _ => row i)
  rw [← mul_sum,sum_comm] at H
  have T := H.trans (sum_le_sum (fun j _ => width hz hn hd (vec b j 1)))
  rw [← mul_sum] at T
  have HH : perimeter z ≤ perimeter b := le_of_mul_le_mul_left T (by norm_num)
  apply HH.trans
  rw [Nat.cast_add,← two_mul (n:ℝ)] at hb
  linarith

theorem perimeter_bound {m : ℕ} (hm : 1 ≤ m) (hn : n = 2*m+1) (hz : Counterclockwise z)
    (hd : DiameterTwo z) :
    perimeter z ≤ n * (2 * reference n m * sn ((n:ℝ)/4) 1) := by
  have hn' : (n:ℝ) = 2*m+1 := by exact_mod_cast hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have he : (m:ℝ)*(π/n) = π/2 - π/(2*(n:ℝ)) := by
    field_simp
    linarith [congrArg (fun x : ℝ => x*π) hn']
  have hs := standard_sin hm (show m < n by omega)
  rw [sn,standard_step,he,sin_pi_div_two_sub] at hs
  refine (finite_perimeter hz (by omega) hd).trans_eq ?_
  rw [reference,sn,standard_step,he,sin_pi_div_two_sub,sn,standard_step,Nat.cast_one,one_mul,
    show π/(n:ℝ)=2*(π/(2*(n:ℝ))) by field_simp,sin_two_mul]
  generalize sin (π/(2*(n:ℝ))) = s
  generalize hc : cos (π/(2*(n:ℝ))) = c at hs ⊢
  field_simp
  ring

end ShortChords
end

/-! ## Rigid -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

variable {R : ℝ}
def score (u x v : ℝ) : ℝ := x*(cos v - cos u) + (v-u)*sin u

theorem cosine_tangent {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (π/2))
    (hv : v ∈ Set.Icc (0:ℝ) (π/2)) : score u 1 v ≤ 0 := by
  have hu' : u ∈ Set.Icc (-(π/2)) (π/2) := ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hu.1,hu.2⟩
  have hv' : v ∈ Set.Icc (-(π/2)) (π/2) := ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hv.1,hv.2⟩
  have h := strictConcaveOn_cos_Icc.concaveOn
  unfold score
  rcases lt_trichotomy u v with hlt|heq|hlt
  · have hh := h.slope_le_of_hasDerivAt hu' hv' hlt (hasDerivAt_cos u)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hlt)] at hh
    linarith
  · simp [heq]
  · have hh := h.le_slope_of_hasDerivAt hv' hu' hlt (hasDerivAt_cos u)
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hh
    linarith

theorem strict_tangent {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (π/2))
    (hv : v ∈ Set.Icc (0:ℝ) (π/2)) (hne : v ≠ u) : score u 1 v < 0 := by
  have H := strictConcaveOn_cos_Icc.2
    (show v ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [hv.1,pi_pos],hv.2⟩)
    (show u ∈ Set.Icc (-(π/2)) (π/2) from ⟨by linarith [hu.1,pi_pos],hu.2⟩)
    hne (show (0:ℝ)<1/2 by norm_num) (show (0:ℝ)<1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at H
  have hm : 1/2*v + 1/2*u ∈ Set.Icc (0:ℝ) (π/2) :=
    ⟨by linarith [hv.1,hu.1],by linarith [hv.2,hu.2]⟩
  have h := cosine_tangent hu hm
  unfold score at *
  linarith

theorem unit_scale {u : ℂ} (h : u ≠ 0) : (‖u‖:ℂ) * unit u = u := by
  have h' : (‖u‖:ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
  unfold unit
  field_simp

variable [NeZero n]
theorem two_bound (hz : Counterclockwise z) (hn : 2 < n) (hR : 0 < R)
    (hs : ∀ i, ratios z R i 1 = 1) (i : Fin n) :
    ratios z R i 2 * cos (step ((n:ℝ)/4)) ≤ cos (advance (sideArg z) i/2) := by
  let h := step ((n:ℝ)/4)
  have hc : 0 < sin h := by simpa [sn,h] using standard_sin le_rfl (show 1<n by omega)
  have hd : (advance (sideArg z) i : Angle) = dir (vec z (shift i 1) 1) - dir (vec z i 1) := by
    rw [advance_dir,side_dir hz,side_dir hz]
  have hu := vec_ne hz i le_rfl (by omega)
  have hv := vec_ne hz (shift i 1) le_rfl (by omega)
  have H := norm_pair hu hv hd (side_turns hz hn i)
  have hs' (j : Fin n) : ‖vec z j 1‖ = 2*R*sin h := by
    simpa [sn,h] using (ratio_eq hR j le_rfl (by omega)).mp (hs j)
  have V : vec z i 2 = ((2*R*sin h : ℝ):ℂ) *
      (unit (vec z i 1) + unit (vec z (shift i 1) 1)) := by
    rw [mul_add, ← hs' i, unit_scale hu,hs' i,← hs' (shift i 1),unit_scale hv]
    simp only [vec,shift_shift,one_add_one_eq_two]
    ring
  change ‖vec z i 2‖ / (2*R*sn ((n:ℝ)/4) 2) * cos h ≤ _
  rw [V,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
    show sn ((n:ℝ)/4) 2 = 2*sin h*cos h by simp only [sn,Nat.cast_ofNat,sin_two_mul,h]]
  have hcos : 0 < cos h := by
    have hh := standard_sin (by decide : 1 ≤ 2) hn
    simp only [sn,Nat.cast_ofNat,sin_two_mul] at hh
    exact pos_of_mul_pos_right hh (show 0 ≤ 2*sin h by positivity)
  field_simp
  linarith

theorem equal_turns (hz : Counterclockwise z) (hn : 2 < n) (hR : 0 < R)
    (hs : ∀ i, ratios z R i 1 = 1) (hg : 0 ≤ gain (ratios z R) 2) (i : Fin n) :
    advance (sideArg z) i = 2*step ((n:ℝ)/4) := by
  let h := step ((n:ℝ)/4)
  have hn' : (2:ℝ)<n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hh : h ∈ Set.Icc (0:ℝ) (π/2) := by
    unfold h
    rw [standard_step]
    exact ⟨by positivity,by rw [div_le_iff₀ hn0]; nlinarith [pi_pos]⟩
  let v (j : Fin n) := advance (sideArg z) j/2
  have hv (j : Fin n) : v j ∈ Set.Icc (0:ℝ) (π/2) := by
    have := side_turns hz hn j
    unfold v
    exact ⟨by linarith, by linarith⟩
  have hvsum : ∑ j, (v j-h) = 0 := by
    simp only [v,div_eq_mul_inv,sum_sub_distrib,← sum_mul,sum_advance,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul,h,standard_step]
    field_simp
    ring
  have hp : 0 ≤ cos h := cos_nonneg_of_mem_Icc ⟨by linarith [hh.1,pi_pos],hh.2⟩
  have LB : 0 ≤ ∑ j, score h 1 (v j) := by
    calc
      _ ≤ gain (ratios z R) 2 * cos h := mul_nonneg hg hp
      _ = ∑ j, (ratios z R j 2 - 1) * cos h := by rw [gain,sum_mul]
      _ ≤ ∑ j, (cos (v j)-cos h) := sum_le_sum fun j _ => by
        rw [sub_mul,one_mul]
        exact sub_le_sub (two_bound hz hn hR hs j) le_rfl
      _ = _ := by simp only [score,one_mul,sum_add_distrib,← sum_mul,hvsum,zero_mul,add_zero]
  have UB (j : Fin n) (_ : j ∈ univ) : score h 1 (v j) ≤ 0 := cosine_tangent hh (hv j)
  have H := (sum_eq_zero_iff_of_nonpos UB).mp (le_antisymm (sum_nonpos UB) LB) i (mem_univ i)
  have hh' : v i = h := by
    by_contra he
    exact (strict_tangent hh (hv i) he).ne H
  change v i = step ((n:ℝ)/4) at hh'
  unfold v at hh'
  linarith

omit [NeZero n] in
theorem ratio_rotation {u v : ℂ} {d : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (he : ‖u‖ = ‖v‖)
    (hd : (d : Angle) = dir v - dir u) (hh : 0 < d ∧ d < π) :
    v = Complex.exp (Complex.I * d) * u := by
  have h : (v/u).arg = d := by
    have H := congrArg Angle.toReal (hd.trans (turn_dir hu hv).symm)
    rw [Angle.toReal_coe_eq_self_iff.mpr ⟨by linarith [pi_pos],hh.2.le⟩,
       turn,Complex.arg_coe_angle_toReal_eq_arg] at H
    exact H.symm
  have e := Complex.norm_mul_exp_arg_mul_I (v/u)
  rw [h, norm_div,he,div_self (norm_ne_zero_iff.mpr hv), Complex.ofReal_one,one_mul,mul_comm] at e
  exact (div_eq_iff hu).mp e.symm

omit [NeZero n] in
theorem rotated_sum (r : ℂ) (hr : ∀ i, vec z (shift i 1) 1 = r * vec z i 1)
    (i : Fin n) (k : ℕ) :
    (r-1) * vec z i k = (r^k - 1) * vec z i 1 := by
  induction k generalizing i with
  | zero => simp [vec,shift_zero]
  | succ k ih =>
    have he : vec z i (k+1) = vec z i 1 + vec z (shift i 1) k := by
      unfold vec
      rw [shift_shift, Nat.add_comm 1 k]
      ring
    rw [he,mul_add,ih,hr,pow_succ]
    ring

omit [NeZero n] in
theorem regular_from_two (hz : Counterclockwise z) (hn : 2 < n) (hR : 0 < R)
    (hs : ∀ i, ratios z R i 1 = 1) (hg : 0 ≤ gain (ratios z R) 2) :
    ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → ratios z R i k = 1 := by
  haveI : NeZero n := ⟨by omega⟩
  let r := root n
  have hs' (j : Fin n) := (ratio_eq hR j le_rfl (by omega : 1 < n)).mp (hs j)
  have hr (j : Fin n) : vec z (shift j 1) 1 = r * vec z j 1 := by
    have H := equal_turns hz hn hR hs hg j
    unfold r root
    refine ratio_rotation (vec_ne hz j le_rfl (by omega)) (vec_ne hz _ le_rfl (by omega))
      ((hs' j).trans (hs' _).symm) ?_ ?_
    · rw [← H,advance_dir,side_dir hz,side_dir hz]
    · rw [← H]; exact side_turns hz hn j
  intro i k hk hkn
  have hk' : k < n := by omega
  have h1 := standard_sin le_rfl (show 1<n by omega)
  have hR1 : ‖r - 1‖ = 2*sn ((n:ℝ)/4) 1 := by
    simpa [r] using rot_norm le_rfl (show 1<n by omega)
  have hRk : ‖r^k - 1‖ = 2*sn ((n:ℝ)/4) k := rot_norm hk hk'
  have H := congrArg (fun w : ℂ => ‖w‖) (rotated_sum r hr i k)
  simp only [norm_mul,hR1,hRk,hs'] at H
  apply (ratio_eq hR i hk hk').mpr
  apply mul_left_cancel₀ (show 2*sn ((n:ℝ)/4) 1 ≠ 0 by positivity)
  rw [H]
  ring

end ShortChords
end

/-! ## Pairing -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

theorem loss_pos {x t : ℝ} (hx : 0 < x) (hne : x ≠ 1) (ht : t ≤ 1/(1+x)) :
    0 < loss t x := by
  let y := √x
  have hy : 0 < y := sqrt_pos.mpr hx
  have he : y^2=x := sq_sqrt hx.le
  have h : (y-1)^2 ≤ phi x := by
    have H := log_le_sub_one_of_pos hy
    unfold phi
    rw [← he,log_pow]
    push_cast
    linarith
  have hs : 0 < (y-1)^4 := by
    rw [show (y-1)^4=((y-1)^2)^2 by ring]
    apply sq_pos_of_ne_zero
    apply pow_ne_zero
    intro hh
    have : y=1 := sub_eq_zero.mp hh
    exact hne (by rw [← he,this]; ring)
  have E : 1/(1+x)/2*(x-1)^2 < (y-1)^2 := by
    field_simp
    rw [← he]
    linarith only [hs]
  unfold loss
  have := mul_le_mul_of_nonneg_right ht (sq_nonneg (x-1))
  linarith

theorem ptolemy (A B C D : ℂ) :
    ‖C-A‖*‖D-B‖ ≤ ‖B-A‖*‖D-C‖ + ‖C-B‖*‖D-A‖ := by
  rw [← norm_mul, ← norm_mul, ← norm_mul,
      show (C-A)*(D-B) = (B-A)*(D-C)+(C-B)*(D-A) by ring]
  exact norm_add_le _ _

theorem chord_pair {z : Fin n → ℂ} (hd : DiameterTwo z) (q a b : ℕ) (i : Fin n) :
    chord z i (q+a) * chord z (shift i a) (q+b) ≤
      chord z i a * chord z (shift i (a+q)) b + chord z (shift i a) q * 2 := by
  have H := ptolemy (z i) (z (shift i a)) (z (shift i (a+q))) (z (shift i (a+q+b)))
  unfold chord
  simp only [shift_shift,← Nat.add_assoc,show q+a=a+q by omega]
  exact H.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hd _ _) (norm_nonneg _)))

theorem sine_identity (N : ℝ) (q a b : ℕ) :
    sn N (q+a)*sn N (q+b) = sn N a*sn N b + sn N q*sn N (q+(a+b)) := by
  simp only [sn,Nat.cast_add,add_mul,sin_add,cos_add]
  linear_combination sin (a*step N)*sin (b*step N) * sin_sq_add_cos_sq (q*step N)

theorem normalize_pair {x y w U V r s t d e m : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (hd : 0 < d) (he : 0 < e) (hm : 0 < m)
    (hid : d*e = r*s+t*m) (hp : U*V ≤ x*y+w*2) :
    U/(2*(1/m)*d) * (V/(2*(1/m)*e)) ≤
      (r*s/(t*m)/(1+r*s/(t*m))) * (x/(2*(1/m)*r) * (y/(2*(1/m)*s))) +
      (1-r*s/(t*m)/(1+r*s/(t*m))) * (w/(2*(1/m)*t)) := by
  have pos : 0 < r*s+t*m := by positivity
  have heq : r*s/(t*m)/(1+r*s/(t*m)) = r*s/(r*s+t*m) := by
    field_simp
    ring
  rw [heq, show 1 - r*s/(r*s+t*m) = t*m/(r*s+t*m) by field_simp; ring,
    ← hid]
  field_simp
  nlinarith

variable {q J : ℕ} {X : Fin n → ℕ → ℝ} {t : ℕ → ℝ}
def quad (X : Fin n → ℕ → ℝ) (a : ℕ) := ∑ i, ((X i a)^2-1)/2
def extra (J : ℕ) (t : ℕ → ℝ) := (∑ a ∈ Ico 1 J, (1-t a))/2
def pairedWeight (q J : ℕ) (t : ℕ → ℝ) (a : ℕ) :=
  1 + t a + (if a = q then extra J t else 0)
def Pairing (q J : ℕ) (t : ℕ → ℝ) (X : Fin n → ℕ → ℝ) : Prop :=
  ∀ a, 1 ≤ a → a < J → ∃ σ τ : Equiv.Perm (Fin n), ∀ i,
    X i (q+a) * X (σ i) (q+(J-a)) ≤
      t a * (X i a * X (τ i) (J-a)) + (1-t a) * X (σ i) q
def odds (N : ℝ) (q J a : ℕ) :=
  sn N a * sn N (J-a) / (sn N q * sn N (q+J))
def mix (N : ℝ) (q J a : ℕ) :=
  odds N q J a / (1 + odds N q J a)

theorem polygon_pairing (hq : 1 ≤ q) (_hJ : J = q ∨ J = q+1)
    (hn : n = 2*(q+J)+1) (hd : DiameterTwo z) :
    Pairing q J (mix ((n:ℝ)/4) q J) (ratios z (reference n (q+J))) := by
  intro a ha haj
  haveI : NeZero n := ⟨by omega⟩
  let N := (n:ℝ)/4
  have hpos (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ q+J) : 0 < sn N j :=
    standard_sin hj (by omega)
  refine ⟨permShift n a, permShift n (a+q), ?_⟩
  intro i
  simp only [permShift_apply,ratios,reference,mix,odds]
  have hid := sine_identity N q a (J-a)
  rw [Nat.add_sub_of_le haj.le] at hid
  exact normalize_pair (hpos a ha (by omega)) (hpos (J-a) (by omega) (by omega))
    (hpos q (by omega) (by omega)) (hpos (q+a) (by omega) (by omega))
    (hpos (q+(J-a)) (by omega) (by omega)) (hpos (q+J) (by omega) le_rfl) hid
    (chord_pair hd q a (J-a) i)

theorem mirror (f : ℕ → ℝ) : (∑ a ∈ Ico 1 J, f (J-a)) = ∑ a ∈ Ico 1 J, f a := by
  apply sum_bij' (fun a _ => J-a) (fun a _ => J-a)
  all_goals intros a ha; simp only [mem_Ico] at *
  all_goals omega

theorem pair_log {x y w U V t : ℝ} (hu : 0 < U) (hv : 0 < V) (ht : 0 ≤ t)
    (h : U*V ≤ t*(x*y) + (1-t)*w) :
    log U + log V ≤ t * ((x^2-1)/2 + (y^2-1)/2) + (1-t) * (w-1) := by
  rw [← log_mul hu.ne' hv.ne']
  have hp := Real.log_le_sub_one_of_pos (mul_pos hu hv)
  linarith [mul_nonneg ht (sq_nonneg (x-y))]

theorem pair_sum (hs : ∀ a, 1 ≤ a → a < J → 0 ≤ t a ∧ t (J-a) = t a)
    (hX : ∀ a, 1 ≤ a → a ≤ q+J → ∀ i, 0 < X i a) (hp : Pairing q J t X) :
    (∑ a ∈ Ico (q+1) (q+J), logs X a) ≤
      (∑ a ∈ Ico 1 J, t a * quad X a) + extra J t * gain X q := by
  let G (a : ℕ) := logs X (q+a)
  let H (a : ℕ) := t a * quad X a
  have h (a : ℕ) (ha : a ∈ Ico 1 J) :
      G a + G (J-a) ≤ H a + H (J-a) + (1-t a)*gain X q := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp ha
    obtain ⟨σ,τ,hp'⟩ := hp a hl hr
    obtain ⟨ht,he⟩ := hs a hl hr
    unfold G H logs quad gain
    rw [he, ← Equiv.sum_comp σ (fun i => log (X i (q+(J-a)))),
        ← Equiv.sum_comp τ (fun i => ((X i (J-a))^2-1)/2), ← Equiv.sum_comp σ (fun i => X i q-1)]
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have hi := pair_log (hX (q+a) (by omega) (by omega) i)
      (hX (q+(J-a)) (by omega) (by omega) (σ i)) ht (hp' i)
    linarith
  have hh := sum_le_sum h
  simp only [sum_add_distrib, mirror G, mirror H, ← sum_mul] at hh
  have hG : ∑ a ∈ Ico 1 J, G a = ∑ a ∈ Ico (q+1) (q+J), logs X a := by
    unfold G
    rw [sum_Ico_add, Nat.add_comm 1 q, Nat.add_comm J q]
  rw [hG] at hh
  unfold H at hh
  unfold extra
  linarith

theorem collect (hq : 1 ≤ q) (hJ : J = q ∨ J = q+1)
    (hzero : J = q → t q = 0)
    (hs : ∀ a, 1 ≤ a → a < J → 0 ≤ t a ∧ t (J-a) = t a)
    (hX : ∀ a, 1 ≤ a → a ≤ q+J → ∀ i, 0 < X i a)
    (hm : ∀ i, X i (q+J) ≤ 1) (hp : Pairing q J t X) :
    (∑ a ∈ Ico 1 (q+J+1), logs X a) ≤
      ∑ a ∈ Ico 1 (q+1), (pairedWeight q J t a * gain X a - ∑ i, loss (t a) (X i a)) := by
  have last : logs X (q+J) ≤ 0 := sum_nonpos fun i _ =>
    log_nonpos (hX _ (by omega) le_rfl i).le (hm i)
  have he (a : ℕ) :
      pairedWeight q J t a * gain X a - (∑ i, loss (t a) (X i a)) =
        logs X a + t a*quad X a + (if a = q then extra J t * gain X a else 0) := by
    have hh : (1+t a) * gain X a - (∑ i, loss (t a) (X i a)) =
        logs X a + t a * quad X a := by
      unfold logs gain quad loss phi
      rw [mul_sum, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    unfold pairedWeight
    split <;> linarith
  have heq : ∑ a ∈ Ico 1 (q+1), t a * quad X a = ∑ a ∈ Ico 1 J, t a * quad X a := by
    rcases hJ with h|h
    · rw [h, sum_Ico_succ_top hq, hzero h, zero_mul, add_zero]
    · rw [h]
  simp_rw [he]
  rw [sum_add_distrib, sum_add_distrib, heq, sum_ite_eq',
      if_pos (show q ∈ Ico 1 (q+1) from mem_Ico.mpr ⟨hq,by omega⟩)]
  rw [sum_Ico_succ_top (by omega : 1 ≤ q+J),
      ← sum_Ico_consecutive _ (by omega : 1 ≤ q+1) (by omega : q+1 ≤ q+J)]
  linarith [pair_sum hs hX hp]

theorem mix_zero (N : ℝ) (q : ℕ) : mix N q q q = 0 := by
  simp [mix,odds,sn]

theorem mix_symm (N : ℝ) (q : ℕ) {a J : ℕ} (hj : a ≤ J) :
    mix N q J (J-a) = mix N q J a := by
  unfold mix odds
  rw [Nat.sub_sub_self hj,mul_comm (sn N (J-a))]

end ShortChords
end

/-! ## Budget -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

variable {q J : ℕ} {N : ℝ}

theorem step_pos (hN : 0 < N) : 0 < step N := by unfold step; positivity

theorem angle_le {j : ℕ} (hN : 0 < N) (hj : (j:ℝ) ≤ N) : j*step N ≤ π/4 := by
  rw [step,← mul_div_assoc,div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hj pi_pos.le]

theorem sn_pos {j : ℕ} (hN : 0 < N) (hj : 1 ≤ j) (hj' : (j:ℝ) ≤ N) : 0 < sn N j :=
  sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast (show 0<j by omega)) (step_pos hN))
    (by linarith [angle_le hN hj',pi_pos])

theorem long_sine (hq : 2 ≤ q) (hJ : J = q ∨ J = q+1)
    (hN : 0 < N) (hn : 4*N = 2*((q:ℝ)+J)+1) : 984/1000 ≤ sn N (q+J) := by
  have hn9 : 9 ≤ 4*N := by
    have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hj2 : (2:ℝ) ≤ J := by exact_mod_cast (show 2 ≤ J by omega)
    linarith
  have he : (((q+J:ℕ):ℝ)*step N) = π/2-step N/2 := by
    unfold step
    push_cast
    field_simp
    linarith [congrArg (fun z : ℝ => z*π) hn]
  rw [sn,he,sin_pi_div_two_sub]
  have hhi : step N ≤ 3.15/9 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*N)).mpr
    linarith [pi_lt_d2]
  have hh := step_pos hN
  exact le_trans (by nlinarith : 984/1000 ≤ 1 - (step N/2)^2 / 2)
    one_sub_sq_div_two_le_cos

theorem mix_bounds (hq : 2 ≤ q) (hJ : J = q ∨ J = q+1)
    (hN : 0 < N) (hn : 4*N = 2*((q:ℝ)+J)+1) (hqN : (q:ℝ) ≤ N)
    {a : ℕ} (ha : 1 ≤ a) (haq : a ≤ q) :
    0 ≤ mix N q J a ∧ mix N q J a ≤ 4*a/(5*N+4*a) ∧ mix N q J a ≤ J/(5*(q:ℝ)) ∧
    ∀ x : ℝ, 0 < x → sn N a*x ≤ sn N (q+J) → mix N q J a ≤ 1/(1+x) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hj0 : (0:ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have ha0 : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hb : (J-a:ℕ) ≤ q := by omega
  have hb' : ((J-a:ℕ):ℝ) ≤ q := by exact_mod_cast hb
  have hh := step_pos hN
  have hsa := sn_pos hN ha (le_trans (by exact_mod_cast haq) hqN)
  have hsq := sn_pos hN (show 1 ≤ q by omega) hqN
  have hm := long_sine hq hJ hN hn
  have hsm : 0 < sn N (q+J) := by linarith
  have hqa := angle_le hN hqN
  have hb0 : 0 ≤ ((J-a:ℕ):ℝ)*step N := by positivity
  have hsb : 0 ≤ sn N (J-a) :=
    sin_nonneg_of_nonneg_of_le_pi hb0 (by linarith [angle_le hN (hb'.trans hqN),pi_pos])
  have hbs : sn N (J-a) ≤ sn N q :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos])
      (by linarith [pi_pos]) (mul_le_mul_of_nonneg_right hb' hh.le)
  have h₀ : 0 ≤ odds N q J a := by unfold odds; positivity
  have h₁ : odds N q J a ≤ sn N a / sn N (q+J) := by
    unfold odds
    field_simp
    exact hbs
  have hπ : step N*N ≤ 4/5 * (984/1000) := by
    unfold step
    field_simp
    linarith [pi_lt_d4]
  have h₂ : odds N q J a ≤ 4*a/(5*N) := by
    refine h₁.trans ?_
    have hsin := sin_le (show 0 ≤ (a:ℝ)*step N by positivity)
    apply (div_le_div_iff₀ hsm (by positivity)).mpr
    change sn N a ≤ a*step N at hsin
    linarith only [mul_le_mul_of_nonneg_right hsin hN.le, mul_le_mul_of_nonneg_left hπ ha0.le,
      mul_le_mul_of_nonneg_left hm ha0.le]
  have hsq' : (4/5)*(q:ℝ)*step N ≤ sn N q := by
    have hsq0 := mul_pos hq0 hh
    have hsq1 : (q:ℝ)*step N ≤ 4/5 := by linarith [pi_lt_four,pi_lt_d2]
    have hsin := sin_gt_sub_cube hsq0 (by linarith)
    unfold sn
    linarith only [hsq0,hsin,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hsq0.le hsq1 2) hsq0.le]
  have h₃ : odds N q J a ≤ (J:ℝ)^2/(4*N*q) := by
    have hden : step N ^ 2 * N * q ≤ sn N q * sn N (q+J) := by
      calc
        _ = (step N*N)*(q*step N) := by ring
        _ ≤ (4/5 * (984/1000))*(q*step N) := by gcongr
        _ = (4/5*q*step N)*(984/1000) := by ring
        _ ≤ _ := mul_le_mul hsq' hm (by norm_num) hsq.le
    have hpair : sn N a * sn N (J-a) ≤ (J:ℝ)^2/4 * step N ^ 2 := by
      calc
        _ ≤ (a*step N)*(((J-a:ℕ):ℝ)*step N) :=
          mul_le_mul (sin_le (by positivity)) (sin_le hb0) hsb (by positivity)
        _ ≤ _ := by
          rw [Nat.cast_sub (show a ≤ J by omega)]
          linarith only [mul_nonneg (sq_nonneg ((J:ℝ)-2*a)) (sq_nonneg (step N))]
    unfold odds
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_right hpair (show 0 ≤ N*q by positivity),
      mul_le_mul_of_nonneg_left hden (sq_nonneg (J:ℝ))]
  have e : (J:ℝ)^2 + 4*N*q ≥ 5*(J:ℝ)*q := by
    rcases hJ with h|h <;> rw [h] at hn ⊢ <;> push_cast at * <;>
      nlinarith [congrArg (fun r : ℝ => r*q) hn]
  unfold mix
  refine ⟨by positivity,?_,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [le_div_iff₀ (by positivity)] at h₂
    linarith
  · calc
      _ ≤ ((J:ℝ)^2/(4*N*q))/(1+(J:ℝ)^2/(4*N*q)) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      _ ≤ _ := by
        field_simp
        linarith only [e,mul_le_mul_of_nonneg_right e hj0.le]
  · intro x hx hx'
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    rw [le_div_iff₀ hsm] at h₁
    have h : odds N q J a * x ≤ 1 := by
      apply le_of_mul_le_mul_left _ hsm
      linarith only [mul_le_mul_of_nonneg_right h₁ hx.le,hx']
    linarith

theorem pairing_budget {t : ℕ → ℝ} (hq : 2 ≤ q) (hJ : J = q ∨ J = q+1)
    (hn : 4*N = 2*((q:ℝ)+J)+1) (hz : J = q → t q = 0)
    (ht : ∀ a, 1 ≤ a → a ≤ q → 0 ≤ t a ∧ t a ≤ J/(5*(q:ℝ))) :
    (∀ a, 1 ≤ a → a ≤ q → 1 ≤ pairedWeight q J t a) ∧
    (∑ a ∈ Ico 1 (q+1), pairedWeight q J t a) ≤ 8*N/5-1 := by
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0:ℝ)<q := by linarith
  have hu : (J:ℝ) ≤ (q:ℝ)+1 := by exact_mod_cast (show J ≤ q+1 by omega)
  have hh : 0 ≤ extra J t := by
    refine div_nonneg (sum_nonneg fun a ha => sub_nonneg.mpr ?_) (by norm_num)
    obtain ⟨hl,hr⟩ := mem_Ico.mp ha
    apply (ht a hl (by omega)).2.trans
    rw [div_le_iff₀ (by positivity)]
    linarith
  constructor
  · intro a ha haq
    have := (ht a ha haq).1
    unfold pairedWeight
    split <;> linarith
  have eh : ∑ a ∈ Ico 1 (q+1), t a = ∑ a ∈ Ico 1 J, t a := by
    rcases hJ with h|h
    · rw [h,sum_Ico_succ_top (show 1 ≤ q by omega),hz h,add_zero]
    · rw [h]
  have hsum : ∑ a ∈ Ico 1 J, t a ≤ ∑ _a ∈ Ico 1 J, (J:ℝ)/(5*q) := by
    refine sum_le_sum fun a ha => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
    exact (ht a h₁ (by omega)).2
  unfold pairedWeight extra
  rw [sum_add_distrib,sum_add_distrib,eh,sum_ite_eq',
    if_pos (mem_Ico.mpr ⟨show 1 ≤ q by omega,lt_add_one q⟩),sum_sub_distrib]
  simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.add_sub_cancel,
    Nat.cast_sub (show 1 ≤ J by omega),Nat.cast_one] at hsum ⊢
  suffices S : (q:ℝ)+((J:ℝ)-1)*(1+(J:ℝ)/(5*q))/2 ≤ 8*N/5-1 by linarith
  rcases hJ with h|h <;> rw [h] at hn ⊢ <;> push_cast at hn ⊢ <;> field_simp <;>
    nlinarith [congrArg (fun r : ℝ => r*q) hn]

end ShortChords
end

/-! ## Odd -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

variable {m : ℕ}

theorem ratio_pos (hz : Counterclockwise z) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) : 0 < ratios z R i k :=
  div_pos (norm_pos_iff.mpr (vec_ne hz i hk hkn))
    (mul_pos (by positivity) (standard_sin hk hkn))

theorem ratio_diameter (hm : 1 ≤ m) (hn : n = 2*m+1) (hd : DiameterTwo z)
    {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    sn ((n:ℝ)/4) k * ratios z (reference n m) i k ≤ sn ((n:ℝ)/4) m := by
  have ha := standard_sin hk hkn
  have hb := standard_sin hm (show m < n by omega)
  have he : chord z i k ≤ 2 := hd (shift i k) i
  unfold ratios reference
  field_simp
  linarith

theorem diameter_core (short : ShortEstimate) {q J : ℕ} (hq : 2 ≤ q) (hJ : J = q ∨ J = q+1)
    (hn : n = 2*(q+J)+1) (hz : Counterclockwise z) (hd : DiameterTwo z)
    (H : 0 ≤ ∑ a ∈ Ico 1 (q+J+1), logs (ratios z (reference n (q+J))) a) :
    ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → ratios z (reference n (q+J)) i k = 1 := by
  let N := (n:ℝ)/4
  let X := ratios z (reference n (q+J))
  let t := mix N q J
  have hR := radius_pos (show 1 ≤ q+J by omega) hn
  have hX (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ q+J) (i : Fin n) : 0 < X i a :=
    ratio_pos hz hR ha (by omega) i
  have hn' : 4*N = 2*((q:ℝ)+J)+1 := by unfold N; rw [hn]; push_cast; ring
  have hj : (q:ℝ) ≤ J := by exact_mod_cast (show q ≤ J by omega)
  have hqN : (q:ℝ) ≤ N := by linarith
  have hN : 0 < N := by
    have : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    linarith
  have hq' : 1 ≤ q := by omega
  have hzero : J = q → t q = 0 := by
    intro h
    unfold t
    rw [h, mix_zero]
  have hmix := @mix_bounds q J N hq hJ hN hn' hqN
  obtain ⟨hw,hW⟩ := pairing_budget hq hJ hn' hzero (fun a ha haq =>
    ⟨(hmix ha haq).1, (hmix ha haq).2.2.1⟩)
  have hs : ∀ a, 1 ≤ a → a < J → 0 ≤ t a ∧ t (J-a) = t a :=
    fun a ha haj => ⟨(hmix ha (by omega)).1, mix_symm N q haj.le⟩
  have hm (i : Fin n) : X i (q+J) ≤ 1 := by
    have hm' := standard_sin (show 1 ≤ q+J by omega) (show q+J<n by omega)
    apply le_of_mul_le_mul_left _ hm'
    rw [mul_one]
    exact ratio_diameter (by omega) hn hd (by omega) (by omega) i
  have hb (a : ℕ) (ha : 1 ≤ a) (haq : a ≤ q) (i : Fin n) :
      t a ≤ 1/(1+X i a) := (hmix ha haq).2.2.2 _
        (hX a ha (by omega) i) (ratio_diameter (by omega) hn hd ha (by omega) i)
  have hc := H.trans (collect hq' hJ hzero hs hX hm (polygon_pairing hq' hJ hn hd))
  have hww : 8*N/5-1 = 2*(n:ℝ)/5-1 := by unfold N; ring
  have hp := perimeter_bound (by omega) hn hz hd
  obtain ⟨hl,heq⟩ := short (t:=t) hq (by omega) hR hz hp hw (hW.trans_eq hww)
    (fun a ha haq => ⟨(hmix ha haq.le).1,(hmix ha haq.le).2.1,hb a ha haq.le⟩)
  have last : 0 ≤ ∑ i, loss (t q) (X i q) := by
    refine sum_nonneg fun i _ => ?_
    by_cases h : X i q=1
    · simp [h,loss,phi]
    exact (loss_pos (hX q hq' (by omega) i) h (hb q hq' le_rfl i)).le
  rw [sum_sub_distrib,
    sum_Ico_succ_top hq' (fun a => ∑ i, loss (t a) (X i a))] at hc
  apply heq.mp
  apply le_antisymm hl
  unfold X at hc last
  linarith

theorem full_comparison_of_short (short : ShortEstimate) : FullComparison := by
  intro n q z R hq hqn hR hz hp
  let w (a : ℕ) : ℝ := if a = q then 2*(n:ℝ)/5-q else 1
  have hw (a : ℕ) (_ : 1 ≤ a) (_ : a ≤ q) : 1 ≤ w a := by
    have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
    have hn' : 4*(q:ℝ) ≤ n := by exact_mod_cast hqn
    unfold w
    split <;> linarith
  have sumw (g : ℕ → ℝ) :
      ∑ a ∈ Ico 1 q, w a * g a = ∑ a ∈ Ico 1 q, g a := by
    refine sum_congr rfl fun a ha => ?_
    have hne := (mem_Ico.mp ha).2.ne
    simp [w,hne]
  have hW : (∑ j ∈ Ico 1 (q+1), w j) ≤ 2*(n:ℝ)/5-1 := by
    have hu := sumw (fun _ => 1)
    simp only [mul_one, sum_const, Nat.card_Ico, nsmul_eq_mul] at hu
    rw [sum_Ico_succ_top (by omega : 1 ≤ q), hu, Nat.cast_sub (by omega : 1 ≤ q)]
    simp [w]
  have ht (a : ℕ) (hl : 1 ≤ a) (ha : a < q) :
      (0:ℝ) ≤ 0 ∧ 0 ≤ 4*a/(5*((n:ℝ)/4)+4*a) ∧ ∀ i, 0 ≤ 1/(1+ratios z R i a) := by
    refine ⟨le_rfl,by positivity,?_⟩
    intro i
    have h := ratio_pos hz hR hl (by omega) i
    positivity
  obtain ⟨bound,eq⟩ := short (t := fun _ => 0) hq hqn hR hz hp.le hw hW ht
  have hphi (a : ℕ) : (∑ i, loss 0 (ratios z R i a)) =
      gain (ratios z R) a - logs (ratios z R) a := by
    simp [loss, phi, gain, logs, sum_sub_distrib]
  rw [sum_Ico_succ_top (by omega : 1 ≤ q), sumw, show w q = 2*(n:ℝ)/5-q by simp [w]] at bound eq
  simp_rw [hphi, sum_sub_distrib] at bound eq
  dsimp only
  constructor
  · linarith
  · rw [← eq]
    constructor <;> intro H <;> linarith

theorem perimeter_gain {R : ℝ} (hn : 1 < n) (hR : 0 < R)
    (hp : perimeter z ≤ n * (2 * R * sn ((n:ℝ)/4) 1)) :
    gain (ratios z R) 1 ≤ 0 := by
  have h := standard_sin le_rfl hn
  unfold gain ratios
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sub_nonpos]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv]
  exact (div_le_iff₀ (by positivity)).mpr hp

theorem zero_sides {X : Fin n → ℕ → ℝ} {w t : ℝ}
    (hX : ∀ i, 0 < X i 1) (hg : gain X 1 ≤ 0) (hw : 0 ≤ w)
    (ht : ∀ i, t ≤ 1/(1+X i 1))
    (H : 0 ≤ w * gain X 1 - ∑ i, loss t (X i 1)) : ∀ i, X i 1 = 1 := by
  have hle : (∑ i, loss t (X i 1)) ≤ 0 := by
    linarith [mul_nonpos_of_nonneg_of_nonpos hw hg]
  have hnon (i : Fin n) (_ : i ∈ univ) : 0 ≤ loss t (X i 1) := by
    by_cases h : X i 1 = 1
    · simp [h,loss,phi]
    exact (loss_pos (hX i) h (ht i)).le
  intro i
  by_contra he
  exact hle.not_gt (sum_pos' hnon ⟨i,mem_univ _,loss_pos (hX i) he (ht i)⟩)

theorem one_outer {J : ℕ} (hJ : J = 1 ∨ J = 1+1)
    (hn : n = 2*(1+J)+1) (hz : Counterclockwise z) (hd : DiameterTwo z)
    (H : 0 ≤ ∑ a ∈ Ico 1 (1+J+1), logs (ratios z (reference n (1+J))) a) :
    ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → ratios z (reference n (1+J)) i k = 1 := by
  let N := (n:ℝ)/4
  let X := ratios z (reference n (1+J))
  let t := mix N 1 J
  have hR := radius_pos (show 1 ≤ 1+J by omega) hn
  have hp := perimeter_bound (by omega) hn hz hd
  have hx (a : ℕ) (ha : 1 ≤ a) (ha' : a ≤ 1+J) (i : Fin n) : 0 < X i a :=
    ratio_pos hz hR ha (by omega) i
  have hs := standard_sin le_rfl (show 1<n by omega)
  have hm := standard_sin (show 1 ≤ 1+J by omega) (show 1+J<n by omega)
  have hup (i : Fin n) : X i (1+J) ≤ 1 := by
    apply le_of_mul_le_mul_left _ hm
    rw [mul_one]
    exact ratio_diameter (by omega) hn hd (by omega) (by omega) i
  have ht (i : Fin n) : 0 ≤ t 1 ∧ t 1 ≤ 1/(1+X i 1) := by
    have hpx := hx 1 le_rfl (by omega) i
    rcases hJ with h|h
    · change 0 ≤ mix N 1 J 1 ∧ mix N 1 J 1 ≤ _
      rw [h,mix_zero]
      exact ⟨le_rfl,by positivity⟩
    have hd' : sn N 1 * X i 1 ≤ sn N (1+J) :=
      ratio_diameter (by omega) hn hd le_rfl (by omega) i
    have he : t 1 = sn N 1 / (sn N (1+J)+sn N 1) := by
      unfold t mix odds
      rw [show J-1=1 by omega]
      change 0 < sn N 1 at hs
      change 0 < sn N (1+J) at hm
      field_simp
    rw [he]
    change 0 < sn N 1 at hs
    change 0 < sn N (1+J) at hm
    refine ⟨by positivity, (div_le_div_iff₀ (by positivity) (by positivity)).mpr ?_⟩
    linarith
  have hZ : 0 ≤ t 1 := (ht ⟨0,by omega⟩).1
  have hu : t 1 ≤ 1 := by
    let i : Fin n := ⟨0,by omega⟩
    have h := hx 1 le_rfl (by omega) i
    exact (ht i).2.trans (by rw [div_le_iff₀ (by positivity)]; linarith)
  have hw : 0 ≤ pairedWeight 1 J t 1 := by
    have HH : 0 ≤ extra J t := by
      apply div_nonneg _ (by norm_num)
      refine sum_nonneg fun a ha => ?_
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
      rw [show a=1 by omega]
      linarith
    simp only [pairedWeight,if_true]
    linarith
  have hpair : Pairing 1 J t X := polygon_pairing le_rfl hJ hn hd
  have hc := collect le_rfl hJ (t:=t) (fun h => by unfold t; rw [h,mix_zero])
    (fun a ha haj => by rw [show a=1 by omega,show J-1=1 by omega]; exact ⟨hZ,rfl⟩) hx hup hpair
  have hb := le_trans H hc
  rw [sum_Ico_succ_top le_rfl, Ico_self,sum_empty,zero_add] at hb
  have hside := zero_sides (X:=X) (hx 1 le_rfl (by omega)) (perimeter_gain (by omega) hR hp)
    hw (fun i => (ht i).2) hb
  apply regular_from_two hz (by omega) hR hside
  have hlast : logs X (1+J) ≤ 0 := sum_nonpos fun i _ =>
    log_nonpos (hx _ (by omega) le_rfl i).le (hup i)
  have h₁ : logs X 1 = 0 := by simp [logs,hside]
  have h₂ : logs X 2 ≤ gain X 2 := sum_le_sum fun i _ =>
    log_le_sub_one_of_pos (hx 2 (by omega) (by omega) i)
  change 0 ≤ ∑ a ∈ Ico 1 (1+J+1), logs X a at H
  change 0 ≤ gain X 2
  rcases hJ with h|h
  · rw [h] at H
    norm_num [sum_Ico_succ_top] at H
    linarith
  · rw [h] at H hlast
    norm_num [sum_Ico_succ_top] at H hlast
    linarith

theorem small_rigidity (hm : 1 ≤ m) (hm' : m < 4) (hn : n = 2*m+1)
    (hz : Counterclockwise z) (hd : DiameterTwo z)
    (H : 0 ≤ ∑ a ∈ Ico 1 (m+1), logs (ratios z (reference n m)) a) :
    ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → ratios z (reference n m) i k = 1 := by
  have hR := radius_pos hm hn
  by_cases h : m = 1
  · have hp := perimeter_bound hm hn hz hd
    subst m
    let X := ratios z (reference n 1)
    have hX (i) : 0 < X i 1 := ratio_pos hz hR le_rfl (by omega) i
    have H₁ : 0 ≤ logs X 1 := by simpa [sum_Ico_succ_top,X] using H
    have Z : 0 ≤ 1 * gain X 1 - ∑ i, loss 0 (X i 1) := by
      simp only [loss,zero_div,zero_mul,sub_zero,phi,sum_sub_distrib,one_mul,gain]
      unfold logs at H₁
      linarith
    have hside := zero_sides hX (perimeter_gain (by omega) hR hp) zero_le_one
      (fun i => by have := hX i; positivity) Z
    intro i k hk hkn
    rw [show k=1 by omega]
    exact hside i
  obtain ⟨J,hJ,rfl⟩ : ∃ J : ℕ, (J=1 ∨ J=1+1) ∧ m=1+J :=
    ⟨m-1,by omega,by omega⟩
  exact one_outer hJ hn hz hd H

theorem polygon_log_of_short (short : ShortEstimate) : PolygonLog := by
  intro n m z hm hn hz hd
  let X := ratios z (reference n m)
  have f (H : 0 ≤ ∑ a ∈ Ico 1 (m+1), logs X a) :
      ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → X i k = 1 := by
    by_cases h : m < 4
    · exact small_rigidity hm h hn hz hd H
    obtain ⟨q,J,hq,hJ,rfl⟩ : ∃ q J : ℕ, 2 ≤ q ∧ (J=q ∨ J=q+1) ∧ m=q+J :=
      ⟨m/2,m-m/2, by omega, by omega, by omega⟩
    exact diameter_core short hq hJ hn hz hd H
  have g (H : ∀ i : Fin n, ∀ k : ℕ, 1 ≤ k → k ≤ n/2 → X i k = 1) :
      ∑ a ∈ Ico 1 (m+1), logs X a = 0 := by
    refine sum_eq_zero fun a ha => ?_
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha
    have he (i : Fin n) : X i a = 1 := H i a h₁ (by omega)
    simp [logs,he]
  refine ⟨?_,fun h => f h.ge,g⟩
  exact le_of_not_gt (fun h => h.ne' (g (f h.le)))

theorem both_of_short (short : ShortEstimate) : FullOdd ∧ FullComparison :=
  ⟨full_odd_of_log (polygon_log_of_short short),full_comparison_of_short short⟩

end ShortChords
end

/-! ## Turns -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

def Angles (u : ℝ) (v : Fin n → ℝ) : Prop :=
  (∀ i, v i ∈ Set.Icc (0:ℝ) (π/2)) ∧ ∑ i, (v i - u) = 0

def ChordTurns : Prop :=
  ∀ (n k b : ℕ) (z : Fin n → ℂ), 2 ≤ k → 4*k ≤ n → 1 ≤ b → b < k →
    Counterclockwise z →
    ∃ v : Fin n → ℝ, Angles (b * step ((n:ℝ)/4)) v ∧
      ∀ i, ‖unit (vec z i k) + unit (vec z (shift i b) k)‖ ≤ 2*cos (v (shift i b))

section
variable [NeZero n]

def chordArg (z : Fin n → ℂ) (k : ℕ) (i : Fin n) := sideArg z i + fan z i k

theorem chord_dir (hz : Counterclockwise z) {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) (i : Fin n) :
    (chordArg z k i : Angle) = dir (vec z i k) := by
  rw [chordArg,Angle.coe_add,side_dir hz,(fan_spec hz i hk hkn).2.2,add_sub_cancel]

theorem chord_step (hz : Counterclockwise z) {k : ℕ} (hk : 2 ≤ k) (hkn : 4*k ≤ n) (i : Fin n) :
    0 < advance (chordArg z k) i ∧ advance (chordArg z k) i < π := by
  have h : (advance (chordArg z k) i : Angle) = dir (vec z (shift i 1) k) - dir (vec z i k) := by
    rw [advance_dir,chord_dir hz (by omega) (by omega),chord_dir hz (by omega) (by omega)]
  have hs := side_turns hz (by omega) i
  have h₁ := fan_spec hz i (show 1 ≤ k by omega) (by omega)
  have h₂ := fan_spec hz (shift i 1) (show 1 ≤ k by omega) (by omega)
  apply between h (interlaced hz i le_rfl (by omega) (by omega))
  all_goals
    unfold advance at *
    unfold chordArg
    linarith

theorem chord_turn_sum (hz : Counterclockwise z) {k b : ℕ} (hk : 2 ≤ k) (hkn : 4*k ≤ n)
    (hb : 1 ≤ b) (hbk : b < k) :
    ∃ d : Fin n → ℝ, (∑ i, d i) = b * (2*π) ∧
      ∀ i, (0 < d i ∧ d i < π) ∧ (d i : Angle) = dir (vec z (shift i b) k) - dir (vec z i k) := by
  let t := advance (chordArg z k)
  have hs : ∑ i, t i = 2*π := sum_advance _
  have ht (i : Fin n) : (t i : Angle) = dir (vec z (shift i 1) k) - dir (vec z i k) := by
    rw [show t = advance (chordArg z k) by rfl,advance_dir,
      chord_dir hz (by omega) (by omega),chord_dir hz (by omega) (by omega)]
  induction b, hb using Nat.le_induction with
  | base =>
    exact ⟨t,by simpa using hs,fun i => ⟨chord_step hz hk hkn i,ht i⟩⟩
  | succ b _ ih =>
    obtain ⟨d,hD,hd⟩ := ih (by omega)
    refine ⟨fun i => d i + t (shift i b),?_,?_⟩
    · rw [sum_add_distrib,hD,sum_shift,hs]
      push_cast
      ring
    · intro i
      have hh : ((d i + t (shift i b) : ℝ) : Angle) =
          dir (vec z (shift i (b+1)) k) - dir (vec z i k) := by
        rw [Angle.coe_add,(hd i).2,ht,shift_shift]
        abel
      have h₁ := (hd i).1
      have h₂ : 0 < t (shift i b) ∧ t (shift i b) < π := chord_step hz hk hkn _
      exact ⟨between hh (interlaced hz i (by omega) hbk (by omega)) (by linarith)
        (by linarith),hh⟩
end

theorem chord_turns : ChordTurns := by
  intro n k b z hk hkn hb hbk hz
  haveI : NeZero n := ⟨by omega⟩
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  obtain ⟨d,hD,hd⟩ := chord_turn_sum hz hk hkn hb hbk
  let v (i : Fin n) := d ((permShift n b).symm i) / 2
  have hv (i : Fin n) : v (shift i b) = d i / 2 := by
    rw [← permShift_apply]
    simp [v]
  refine ⟨v,⟨?_,?_⟩,?_⟩
  · intro i
    have H := (hd ((permShift n b).symm i)).1
    unfold v
    exact ⟨by linarith, by linarith⟩
  · rw [sum_sub_distrib,← sum_shift b v,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    simp_rw [hv]
    simp_rw [div_eq_mul_inv (d _) 2]
    rw [← sum_mul,hD,step]
    field_simp
    ring
  · intro i
    rw [hv]
    exact norm_pair (vec_ne hz i (by omega) (by omega))
      (vec_ne hz _ (by omega) (by omega)) (hd i).2 (hd i).1

def front (z : Fin n → ℂ) (a k : ℕ) :=
  ∑ i, dot (vec z i a) (unit (vec z i k))
def back (z : Fin n → ℂ) (a b k : ℕ) :=
  ∑ i, dot (vec z (shift i b) a) (unit (vec z i k))

theorem both_ends [NeZero n] {z : Fin n → ℂ} {a b k : ℕ} {v : Fin n → ℝ}
    (hv : ∀ i, ‖unit (vec z i k) + unit (vec z (shift i b) k)‖ ≤ 2*cos (v (shift i b))) :
    front z a k + back z a b k ≤ 2 * ∑ i, chord z i a * cos (v i) := by
  unfold front back
  rw [← sum_shift b (fun i => dot (vec z i a) (unit (vec z i k))),
    ← sum_shift b (fun i => chord z i a * cos (v i)), ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := (dot_norm (vec z (shift i b) a) _).trans
    (mul_le_mul_of_nonneg_left (hv i) (norm_nonneg _))
  simp only [dot, map_add, mul_add, Complex.add_re] at *
  unfold chord vec at *
  linarith

theorem decomposed (z : Fin n → ℂ) {a b k : ℕ} (he : b+a=k) :
    front z b k + back z a b k = ∑ i, chord z i k := by
  unfold front back
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h : vec z i b + vec z (shift i b) a = vec z i k := by
    unfold vec; rw [shift_shift,he]; ring
  unfold dot
  rw [← Complex.add_re, ← add_mul, h]
  exact dot_unit _

theorem projected_lengths {q : ℕ} {z : Fin n → ℂ}
    (hq : 2 ≤ q) (hqn : 4*q ≤ n) (hz : Counterclockwise z)
    {k a : ℕ} (hk : 2 ≤ k) (hkq : k ≤ q) (ha : 1 ≤ a) (hak : a < k) :
    ∃ v w : Fin n → ℝ, Angles (((k-a:ℕ):ℝ)*step ((n:ℝ)/4)) v ∧ Angles (a*step ((n:ℝ)/4)) w ∧
        ∑ i, chord z i k ≤ (∑ i, chord z i a * cos (v i)) + ∑ i, chord z i (k-a)*cos (w i) := by
   haveI : NeZero n := ⟨by omega⟩
   obtain ⟨v,hv,dv⟩ := chord_turns n k (k-a) z hk (by omega) (by omega) (by omega) hz
   obtain ⟨w,hw,dw⟩ := chord_turns n k a z hk (by omega) ha hak hz
   refine ⟨v,w,hv,hw,?_⟩
   linarith only [both_ends (a:=a) dv, both_ends (a:=k-a) dw,
      decomposed z (a:=a) (b:=k-a) (k:=k) (by omega),
      decomposed z (a:=k-a) (b:=a) (k:=k) (by omega)]

end ShortChords
end

/-! ## Projection -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

def cost (u x : ℝ) : ℝ := sSup (score u x '' Set.Icc 0 (π/2))

theorem attained (u x : ℝ) :
    ∃ v ∈ Set.Icc (0:ℝ) (π/2), cost u x = score u x v ∧
      ∀ w ∈ Set.Icc (0:ℝ) (π/2), score u x w ≤ score u x v := by
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr pi_div_two_pos.le)
    (show ContinuousOn (score u x) _ by unfold score; fun_prop)
  refine ⟨v,hv,?_,fun w hw => hm hw⟩
  apply IsGreatest.csSup_eq
  exact ⟨⟨v,hv,rfl⟩, by rintro _ ⟨w,hw,rfl⟩; exact hm hw⟩

theorem score_le {u x v : ℝ} (hv : v ∈ Set.Icc (0:ℝ) (π/2)) :
    score u x v ≤ cost u x := by
  obtain ⟨w,_,he,hm⟩ := attained u x
  exact he.symm ▸ hm v hv

theorem cost_one {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) (π/2)) : cost u 1 = 0 := by
  have lower := score_le (x:=1) (u:=u) hu
  simp [score] at lower
  obtain ⟨v,hv,he,_⟩ := attained u 1
  exact le_antisymm (he.trans_le (cosine_tangent hu hv)) lower

theorem project_one {u : ℝ} {v : Fin n → ℝ} (X : Fin n → ℝ) (hv : Angles u v) :
    (∑ i, X i * cos (v i)) ≤
      cos u * (∑ i, X i) + ∑ i, cost u (X i) := by
  calc
    _ = ∑ i, (cos u * X i + score u (X i) (v i) - (v i-u)*sin u) := by
      exact sum_congr rfl fun i _ => by unfold score; ring
    _ ≤ _ := by
      rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, hv.2, zero_mul, sub_zero, mul_sum]
      exact add_le_add le_rfl (sum_le_sum fun i _ => score_le (hv.1 i))

def revenue (N : ℝ) (X : Fin n → ℕ → ℝ) (a : ℕ) := sn N a * gain X a
def err (N : ℝ) (X : Fin n → ℕ → ℝ) (k a : ℕ) :=
  ∑ i, cost ((k-a:ℕ)*step N) (X i a)
def piece (N : ℝ) (X : Fin n → ℕ → ℝ) (k a : ℕ) :=
  cs N (k-a)*revenue N X a + sn N a * err N X k a

theorem two_pieces {q k a : ℕ} {R : ℝ}
    (hq : 2 ≤ q) (hqn : 4*q ≤ n) (hz : Counterclockwise z) (hR : 0 < R)
    (hk : 2 ≤ k) (hkq : k ≤ q) (ha : 1 ≤ a) (hak : a < k) :
    let N := (n:ℝ)/4
    let X := ratios z R
    revenue N X k ≤ piece N X k a + piece N X k (k-a) := by
  let N := (n:ℝ)/4
  let X := ratios z R
  obtain ⟨v,w,hv,hw,hl⟩ := projected_lengths hq hqn hz hk hkq ha hak
  have he (j:ℕ) (hj : 1 ≤ j) (hj' : j ≤ q) (f : Fin n → ℝ) :
      2*R * (sn N j * ∑ i, X i j * f i) = ∑ i, chord z i j * f i := by
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have hs : 0 < sn N j := standard_sin hj (by omega)
    change 2*R*(sn N j*(chord z i j/(2*R*sn N j)*f i))=_
    field_simp
  have hh := he k (by omega) hkq (fun _=>1)
  simp only [mul_one] at hh
  have H : sn N k * (∑ i, X i k) ≤
      sn N a * (∑ i, X i a*cos (v i)) + sn N (k-a) * (∑ i, X i (k-a)*cos (w i)) := by
    apply le_of_mul_le_mul_left _ (show 0<2*R by positivity)
    rw [mul_add, hh, he a ha (by omega), he (k-a) (by omega) (by omega)]
    exact hl
  have A : 0 < sn N a := standard_sin ha (by omega)
  have B : 0 < sn N (k-a) := standard_sin (by omega) (by omega)
  have hp := H.trans (add_le_add
    (mul_le_mul_of_nonneg_left (project_one (fun i => X i a) hv) A.le)
    (mul_le_mul_of_nonneg_left (project_one (fun i => X i (k-a)) hw) B.le))
  have trig : sn N k = sn N a*cs N (k-a) + sn N (k-a)*cs N a := by
    have Hk : (k:ℝ) = a + ((k-a:ℕ):ℝ) := by exact_mod_cast (show k=a+(k-a) by omega)
    unfold sn cs
    rw [Hk,add_mul,sin_add]
    ring
  change revenue N X k ≤ piece N X k a + piece N X k (k-a)
  simp only [piece,revenue,err,gain,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mul_one,Nat.sub_sub_self hak.le,cs] at *
  unfold N at *
  linarith only [hp,congrArg (fun r : ℝ => r*n) trig]

theorem averaged_split {q k : ℕ} {R : ℝ}
    (hq : 2 ≤ q) (hqn : 4*q ≤ n) (hz : Counterclockwise z) (hR : 0 < R)
    (hk : 2 ≤ k) (hkq : k ≤ q) :
    let N := (n:ℝ)/4
    let X := ratios z R
    revenue N X k ≤ 2/((k:ℝ)-1) * ∑ a ∈ Ico 1 k, piece N X k a := by
  let N := (n:ℝ)/4
  let X := ratios z R
  have H := sum_le_sum (s:=Ico 1 k) (fun a ha =>
    two_pieces hq hqn hz hR hk hkq (mem_Ico.mp ha).1 (mem_Ico.mp ha).2)
  change (∑ _a ∈ Ico 1 k, revenue N X k) ≤
    ∑ a ∈ Ico 1 k, (piece N X k a + piece N X k (k-a)) at H
  rw [sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub (show 1 ≤ k by omega),Nat.cast_one,
    sum_add_distrib,mirror (piece N X k)] at H
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  dsimp only
  rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < (k:ℝ)-1)]
  unfold N X at H
  linarith

end ShortChords
end

/-! ## Elimination -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

variable {N : ℝ} {q : ℕ} {w : ℕ → ℝ}
def share (k : ℕ) := 2 / ((k:ℝ)-1)
def initial (N : ℝ) (w : ℕ → ℝ) (a : ℕ) := w a / sn N a
def coeff (N : ℝ) (q : ℕ) (w : ℕ → ℝ) (a : ℕ) : ℝ :=
  initial N w a + ∑ k ∈ Ico (a+1) (q+1),
    if _h : a < k ∧ k ≤ q then coeff N q w k * share k * cs N (k-a) else 0
termination_by q - a
decreasing_by omega

def pass (N : ℝ) (q : ℕ) (w : ℕ → ℝ) (k : ℕ) := coeff N q w k * share k

theorem coeff_eq (N : ℝ) (q : ℕ) (w : ℕ → ℝ) (a : ℕ) :
    coeff N q w a = initial N w a +
      ∑ k ∈ Ico (a+1) (q+1), pass N q w k * cs N (k-a) := by
  rw [coeff]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h := mem_Ico.mp hk
  rw [dif_pos (by omega)]
  rfl

theorem share_pos {k : ℕ} (hk : 2 ≤ k) : 0 < share k := by
  have hh : (2:ℝ) ≤ k := by exact_mod_cast hk
  exact div_pos (by norm_num) (by linarith)

theorem coeff_nonneg (hN : 0<N) (hqN : (q:ℝ) ≤ N)
    (hw : ∀ a, 1 ≤ a → a ≤ q → 1 ≤ w a) (a : ℕ) (ha : 1 ≤ a) (haq : a ≤ q) :
    0 ≤ coeff N q w a := by
  rw [coeff_eq]
  have hs := sn_pos hN ha (le_trans (by exact_mod_cast haq) hqN)
  refine add_nonneg (div_nonneg (zero_le_one.trans (hw a ha haq)) hs.le)
    (sum_nonneg fun k hk => ?_)
  obtain ⟨hl,hu⟩ := mem_Ico.mp hk
  have hi := coeff_nonneg hN hqN hw k (by omega) (by omega)
  refine mul_nonneg (mul_nonneg hi (share_pos (by omega)).le) ?_
  have h := angle_le hN (le_trans (by exact_mod_cast (show k-a ≤ q by omega)) hqN)
  have := step_pos hN
  exact cos_nonneg_of_mem_Icc ⟨le_trans (by linarith [pi_pos])
    (show 0 ≤ ((k-a:ℕ):ℝ)*step N by positivity),by linarith [pi_pos]⟩
termination_by q - a
decreasing_by omega

theorem triangle_sum (f : ℕ → ℕ → ℝ) (q : ℕ) :
    (∑ k ∈ Ico 1 (q+1), ∑ a ∈ Ico 1 k, f a k) =
    ∑ a ∈ Ico 1 q, ∑ k ∈ Ico (a+1) (q+1), f a k := by
  let S := Ico 1 (q+1)
  have hL (k : ℕ) (hk : k ∈ S) : Ico 1 k = S.filter (fun a => a < k) := by
    ext a; simp [S] at *; omega
  have hR (a : ℕ) (ha : a ∈ S) : Ico (a+1) (q+1) = S.filter (fun k => a < k) := by
    ext k; simp [S] at *; omega
  calc
    _ = ∑ k ∈ S, ∑ a ∈ S, if a < k then f a k else 0 := by
      exact sum_congr rfl fun k hk => by rw [hL k hk,sum_filter]
    _ = ∑ a ∈ S, ∑ k ∈ Ico (a+1) (q+1), f a k := by
      rw [sum_comm]
      exact sum_congr rfl fun a ha => by rw [hR a ha,sum_filter]
    _ = _ := by
      by_cases h : 1 ≤ q
      · unfold S; rw [sum_Ico_succ_top h]; simp
      · have : q = 0 := by omega
        simp [S,this]

def weight (N : ℝ) (q : ℕ) (w : ℕ → ℝ) (a k : ℕ) := sn N a * pass N q w k

theorem eliminate (hN : 0<N) (hqN : (q:ℝ) ≤ N) (hq : 2 ≤ q)
    (hw : ∀ a, 1 ≤ a → a ≤ q → 1 ≤ w a) (X : Fin n → ℕ → ℝ)
    (sp : ∀ k, 1 ≤ k → k ≤ q →
      revenue N X k ≤ share k * ∑ a ∈ Ico 1 k, piece N X k a) :
    ∑ a ∈ Ico 1 (q+1), w a * gain X a ≤
      ∑ a ∈ Ico 1 q, ∑ i, ∑ k ∈ Ico (a+1) (q+1),
        weight N q w a k * cost ((k-a:ℕ)*step N) (X i a) := by
  let p := pass N q w
  let G a := (∑ k ∈ Ico (a+1) (q+1), p k*cs N (k-a)) * revenue N X a
  have row (k : ℕ) (hk : k ∈ Ico 1 (q+1)) :
      w k * gain X k + G k ≤ ∑ a ∈ Ico 1 k, p k * piece N X k a := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have H := mul_le_mul_of_nonneg_left (sp k hl (by omega))
      (coeff_nonneg hN hqN hw k hl (by omega))
    rw [← mul_assoc,coeff_eq N q w k,add_mul] at H
    have E : initial N w k * revenue N X k = w k * gain X k := by
      have hs := sn_pos hN hl (le_trans (by exact_mod_cast (show k ≤ q by omega)) hqN)
      unfold initial revenue
      field_simp
    rw [E] at H
    rw [← mul_sum]
    rw [← coeff_eq] at H
    exact H
  have h := sum_le_sum row
  rw [sum_add_distrib,triangle_sum (fun a k => p k * piece N X k a)] at h
  have e : ∑ a ∈ Ico 1 (q+1), G a = ∑ a ∈ Ico 1 q, G a := by
    rw [sum_Ico_succ_top (show 1 ≤ q by omega)]
    simp [G]
  rw [e] at h
  refine le_of_add_le_add_right (h.trans_eq ?_)
  rw [← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm (s:=univ) (t:=Ico (a+1) (q+1))]
  unfold G
  rw [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  unfold piece err weight
  rw [← mul_sum]
  unfold p
  ring

end ShortChords
end

/-! ## Capacity -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

variable {N : ℝ} {q : ℕ} {w : ℕ → ℝ}
theorem sine_lower {x : ℝ} (hx : 0 ≤ x) : x - x^3/6 ≤ sin x := by
  let f (y : ℝ) := sin y - y + y^3/6
  have H (y : ℝ) : HasDerivAt f (cos y - 1 + y^2/2) y := by
    convert ((hasDerivAt_sin y).sub (hasDerivAt_id' y)).add
      (((hasDerivAt_id' y).pow 3).div_const 6) using 1
    norm_num
    ring
  have h := monotoneOn_of_hasDerivWithinAt_nonneg (f:=f) (f':=fun y => cos y-1+y^2/2)
    (convex_Icc 0 x) (by unfold f; fun_prop) (fun y _ => (H y).hasDerivWithinAt)
    (fun y _ => by linarith [one_sub_sq_div_two_le_cos (x:=y)])
  have h' := h (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [f,sin_zero] at h'
  linarith

theorem sine_ratio (hN : 0<N) {j : ℕ} (hj : 1 ≤ j) (hjN : (j:ℝ) ≤ N) :
    step N*j / sn N j ≤ 1 + 5/(43*N^2) * (j:ℝ)^2 := by
  let x := j * step N
  have hx : 0 < x := mul_pos (by exact_mod_cast (show 0<j by omega)) (step_pos hN)
  have he : x^2 ≤ 5/8*((j:ℝ)/N)^2 := by
    unfold x step
    field_simp
    nlinarith [pi_lt_d2,pi_pos]
  have h₀ : x^2 ≤ 5/8 := by
    have := div_le_one_of_le₀ hjN hN.le
    have h : 0 ≤ (j:ℝ)/N := by positivity
    nlinarith
  have hs : 43/48*x ≤ sin x := by nlinarith [sine_lower hx.le,mul_le_mul_of_nonneg_right h₀ hx.le]
  have H : x ≤ (1+5/43*((j:ℝ)/N)^2)*sin x := by
    linarith only [sine_lower hx.le,mul_le_mul_of_nonneg_right he hx.le,
      mul_le_mul_of_nonneg_left hs (sq_nonneg ((j:ℝ)/N))]
  rw [div_le_iff₀ (sn_pos hN hj hjN),mul_comm (step N),
    show 5/(43*N^2)*(j:ℝ)^2 = 5/43*((j:ℝ)/N)^2 by ring]
  exact H

theorem moment (_hN : 0<N) (hqN : (q:ℝ)≤N) (hq : 2 ≤ q)
    (hw : ∀ a, 1 ≤ a → a ≤ q → 1 ≤ w a)
    (hW : (∑ j ∈ Ico 1 (q+1), w j) ≤ 8*N/5-1) :
    ∑ j ∈ Ico 1 (q+1), (j:ℝ)^2*w j ≤ 14/15*N^3 := by
  have hs : ∑ j ∈ Ico 1 (q+1), (j:ℝ)^2 ≤ (q:ℝ)^3/3+q^2 := by
    rw [sum_Ico_succ_top (show 1 ≤ q by omega)]
    apply add_le_add_left
    have H (i : ℕ) (_ : i ∈ Ico 1 q) :
        (i:ℝ)^2 ≤ (↑(i+1:ℕ):ℝ)^3/3 - (i:ℝ)^3/3 := by
      push_cast
      linarith [Nat.cast_nonneg (α:=ℝ) i]
    have h := sum_le_sum H
    rw [sum_Ico_sub (fun i => (i:ℝ)^3/3) (by omega : 1 ≤ q)] at h
    linarith
  have H (i : ℕ) (hi : i ∈ Ico 1 (q+1)) :
      (i:ℝ)^2*w i ≤ (i:ℝ)^2 + (q:ℝ)^2*(w i-1) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    have h : (i:ℝ)^2 ≤ (q:ℝ)^2 := by gcongr; omega
    linarith [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (hw i hl (by omega)))]
  have he := sum_le_sum H
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,Nat.card_Ico,Nat.add_sub_cancel,
      nsmul_eq_mul,mul_one] at he
  have h₁ := mul_le_mul_of_nonneg_left hW (sq_nonneg (q:ℝ))
  have h₂ : 0 ≤ (N-q)*(14*N^2+14*N*q-10*(q:ℝ)^2) := by
    apply mul_nonneg (sub_nonneg.mpr hqN)
    nlinarith only [sq_nonneg N, mul_le_mul_of_nonneg_right hqN (Nat.cast_nonneg (α:=ℝ) q),
      mul_nonneg (le_trans (Nat.cast_nonneg (α:=ℝ) q) hqN) (Nat.cast_nonneg (α:=ℝ) q)]
  linarith only [hs,he,h₁,h₂]

theorem cap (hN : 0<N) (hqN : (q:ℝ)≤N) (hq : 2 ≤ q)
    (hw : ∀ a, 1 ≤ a → a ≤ q → 1 ≤ w a)
    (hW : (∑ j ∈ Ico 1 (q+1), w j) ≤ 8*N/5-1) :
    step N*(∑ j ∈ Ico 1 (q+1), j * initial N w j) ≤ 171/100*N-1 := by
  have H (j : ℕ) (hj : j ∈ Ico 1 (q+1)) :
      step N * (j * initial N w j) ≤ w j + 5/(43*N^2)*((j:ℝ)^2*w j) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have h := sine_ratio hN hl (le_trans (by exact_mod_cast (show j≤q by omega)) hqN)
    unfold initial
    convert mul_le_mul_of_nonneg_right h (zero_le_one.trans (hw j hl (by omega))) using 1 <;> ring
  have h := sum_le_sum H
  simp only [sum_add_distrib,← mul_sum] at h
  have H' := mul_le_mul_of_nonneg_left (moment hN hqN hq hw hW)
    (show (0:ℝ) ≤ 5/(43*N^2) by positivity)
  have E : 5/(43*N^2)*(14/15*N^3) ≤ (171/100-8/5)*N := by field_simp; norm_num
  linarith only [h,hW,H',E]
theorem first_Ico {a b : ℕ} (h : a < b) (f : ℕ → ℝ) :
    ∑ k ∈ Ico a b, f k = f a + ∑ k ∈ Ico (a+1) b, f k := by
  rw [← sum_Ico_consecutive f (by omega : a ≤ a+1) h,sum_Ico_succ_top (show a ≤ a from le_rfl)]
  simp


def tail (N : ℝ) (q : ℕ) (w : ℕ → ℝ) (p : ℕ) := ∑ k ∈ Ico (p+1) (q+1), pass N q w k

theorem tail_charge (hN : 0<N) (hqN : (q:ℝ)≤N)
    (hw : ∀ a, 1 ≤ a → a ≤ q → 1 ≤ w a) (p : ℕ) (hp : 1≤p) (hpq : p≤q) :
    (p:ℝ)*(p+1)*tail N q w p ≤ 2*(∑ k ∈ Ico (p+1) (q+1), k * initial N w k) := by
  rcases eq_or_lt_of_le hpq with h|h
  · simp [tail,h]
  have hi := tail_charge hN hqN hw (p+1) (by omega) h
  have he : tail N q w p = pass N q w (p+1) + tail N q w (p+1) := by
    unfold tail
    rw [first_Ico (by omega : p+1 < q+1)]
  have hc : coeff N q w (p+1) ≤ initial N w (p+1) + tail N q w (p+1) := by
    rw [coeff_eq]
    refine add_le_add le_rfl (sum_le_sum fun k hk => ?_)
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    have H := mul_nonneg (coeff_nonneg hN hqN hw k (by omega) (by omega))
      (share_pos (by omega : 2 ≤ k)).le
    exact mul_le_of_le_one_right H (cos_le_one _)
  have heq : (p:ℝ) * pass N q w (p+1) = 2*coeff N q w (p+1) := by
    unfold pass share
    have hp0 : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
    rw [Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    field_simp
  rw [he,first_Ico (by omega : p+1 < q+1)]
  simp only [Nat.cast_add,Nat.cast_one] at hi ⊢
  linarith only [hi,congrArg (fun x : ℝ => x*(p+1)) heq,
    mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (p:ℝ)+1)]
termination_by q - p
decreasing_by omega

def TailBound (N : ℝ) (q a : ℕ) (L : ℕ → ℝ) : Prop :=
  ∀ p : ℕ, a ≤ p → p < q →
    (∑ k ∈ Ico (p+1) (q+1), L k) ≤ 2*a*(171/100*N-p-1) / ((p:ℝ)*(p+1))

theorem trig_tail (hN : 0<N) (hqN : (q:ℝ)≤N) (hq : 2 ≤ q)
    (hw : ∀ a, 1 ≤ a → a ≤ q → 1 ≤ w a)
    (hW : (∑ j ∈ Ico 1 (q+1), w j) ≤ 8*N/5-1) {a : ℕ} (ha : 1 ≤ a) :
    TailBound N q a (weight N q w a) := by
  intro p hap hpq
  have hh := step_pos hN
  have low (j : ℕ) (hj : j ∈ Ico 1 (p+1)) :
      1 ≤ step N * (j * initial N w j) := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hj
    have hs := sn_pos hN hl (le_trans (by exact_mod_cast (show j ≤ q by omega)) hqN)
    have H : sn N j ≤ j*step N := sin_le (by positivity)
    unfold initial
    field_simp
    linarith [mul_le_mul_of_nonneg_left (hw j hl (by omega)) (show 0 ≤ j*step N by positivity)]
  have hi := sum_le_sum low
  rw [sum_const,Nat.card_Ico,Nat.add_sub_cancel,nsmul_eq_mul,mul_one,← mul_sum] at hi
  have hc := cap hN hqN hq hw hW
  rw [← sum_Ico_consecutive _ (by omega : 1 ≤ p+1) (by omega : p+1 ≤ q+1),mul_add] at hc
  have ht := tail_charge hN hqN hw p (by omega) hpq.le
  have ht0 : 0 ≤ tail N q w p := by
    refine sum_nonneg fun k hk => ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp hk
    exact mul_nonneg (coeff_nonneg hN hqN hw k (by omega) (by omega))
      (share_pos (by omega : 2≤k)).le
  have hpp : 0 < (p:ℝ) := by exact_mod_cast (show 0<p by omega)
  unfold weight
  rw [← mul_sum,le_div_iff₀ (by positivity)]
  change sn N a * tail N q w p * _ ≤ _
  have hs : sn N a ≤ a*step N := sin_le (by positivity)
  have E : step N*((p:ℝ)*(p+1)*tail N q w p) ≤ 2*(171/100*N-p-1) := by
    linarith only [hi,hc,mul_le_mul_of_nonneg_left ht hh.le]
  linarith only [mul_le_mul_of_nonneg_left E (Nat.cast_nonneg (α:=ℝ) a),
    mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ tail N q w p * ((p:ℝ)*(p+1)))]

end ShortChords
end

/-! ## Assembly -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- Lemma 4, indexed by the parent span r = a+b. -/
def OneChord : Prop :=
  ∀ {N t x : ℝ} {a q : ℕ} {L : ℕ → ℝ},
    0 < N → (q:ℝ) ≤ N → 1 ≤ a → a < q →
    (∀ k, a < k → k ≤ q → 0 ≤ L k) → TailBound N q a L →
    0 < x → x ≠ 1 → 0 ≤ t → t ≤ 4*a/(5*N+4*a) → t ≤ 1/(1+x) →
    ∑ k ∈ Ico (a+1) (q+1), L k * cost ((k-a:ℕ)*step N) x < loss t x

theorem short_of_scalar (key : OneChord) : ShortEstimate := by
  intro n z R q w t hq hqn hR hz hp hw hW ht
  let N := (n:ℝ)/4
  let X := ratios z R
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0<n by omega)
  have hN : 0 < N := by unfold N; positivity
  have hqN : (q:ℝ) ≤ N := by
    have hh : 4*(q:ℝ) ≤ n := by exact_mod_cast hqn
    unfold N
    linarith
  have hX (a : ℕ) (ha : 1 ≤ a) (haq : a < q) (i : Fin n) : 0 < X i a :=
    ratio_pos hz hR ha (by omega) i
  rw [show 2*(n:ℝ)/5 = 8*N/5 by unfold N; ring] at hW
  have sp (k : ℕ) (hk : 1 ≤ k) (hkq : k ≤ q) :
      revenue N X k ≤ share k * ∑ a ∈ Ico 1 k, piece N X k a := by
    rcases eq_or_lt_of_le hk with h|h
    · subst k
      rw [Ico_self,sum_empty,mul_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (standard_sin le_rfl (by omega : 1<n)).le
        (perimeter_gain (by omega) hR hp)
    exact averaged_split hq hqn hz hR h hkq
  have he := eliminate hN hqN hq hw X sp
  let E (a : ℕ) (i : Fin n) :=
    ∑ k ∈ Ico (a+1) (q+1), weight N q w a k * cost ((k-a:ℕ)*step N) (X i a)
  have pairs (a : ℕ) (ha : a ∈ Ico 1 q) (i : Fin n) :
      E a i ≤ loss (t a) (X i a) ∧ (X i a ≠ 1 → E a i < loss (t a) (X i a)) := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp ha
    by_cases h : X i a = 1
    · have hzero : E a i = 0 := by
        unfold E
        rw [h]
        refine sum_eq_zero fun k hk => ?_
        obtain ⟨ha',hk'⟩ := mem_Ico.mp hk
        have h₁ := step_pos hN
        have h₂ := angle_le hN (le_trans (by exact_mod_cast (show k-a ≤ q by omega)) hqN)
        rw [cost_one ⟨by positivity,by linarith [pi_pos]⟩,mul_zero]
      simp [h,hzero,loss,phi]
    have hL (k : ℕ) (har : a < k) (hrq : k ≤ q) : 0 ≤ weight N q w a k :=
      mul_nonneg (sn_pos hN hl (le_trans (by exact_mod_cast hr.le) hqN)).le
        (mul_nonneg (coeff_nonneg hN hqN hw k (by omega) hrq) (share_pos (by omega : 2≤k)).le)
    obtain ⟨ht0,ht1,htx⟩ := ht a hl hr
    have hh := key hN hqN hl hr hL (trig_tail hN hqN hq hw hW hl) (hX a hl hr i) h ht0 ht1 (htx i)
    exact ⟨hh.le, fun _ => hh⟩
  have lift (a : ℕ) (ha : a ∈ Ico 1 q) :
      (∑ i, E a i) ≤ ∑ i, loss (t a) (X i a) :=
    sum_le_sum fun i _ => (pairs a ha i).1
  have eq (e : (∑ k ∈ Ico 1 (q+1), w k * gain X k) =
        ∑ a ∈ Ico 1 q, ∑ i, loss (t a) (X i a)) (a : ℕ)
        (ha : 1 ≤ a) (haq : a < q) (i : Fin n) : X i a = 1 := by
    by_contra h
    have ham := mem_Ico.mpr ⟨ha, haq⟩
    have ha' : (∑ i, E a i) < ∑ i, loss (t a) (X i a) :=
      sum_lt_sum (fun j _ => (pairs a ham j).1) ⟨i,mem_univ _,(pairs a ham i).2 h⟩
    exact (he.trans_lt (sum_lt_sum lift ⟨a,ham,ha'⟩)).ne e
  have zeros (H : ∀ a, 1 ≤ a → a < q → ∀ i, X i a = 1) :
      (∑ a ∈ Ico 1 q, w a * gain X a) = 0 ∧
      (∑ a ∈ Ico 1 q, ∑ i, loss (t a) (X i a)) = 0 := by
    constructor <;> apply sum_eq_zero <;> intro a ha <;>
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha <;> simp [gain,H a h₁ h₂,loss,phi]
  refine ⟨he.trans (sum_le_sum lift),?_,?_⟩
  · intro ee
    have H := eq ee
    have Z := zeros H
    change (∑ k ∈ Ico 1 (q+1), w k * gain X k) =
        ∑ a ∈ Ico 1 q, ∑ i, loss (t a) (X i a) at ee
    rw [sum_Ico_succ_top (show 1 ≤ q by omega),Z.1,Z.2,zero_add] at ee
    have hq0 : gain X q = 0 :=
      (mul_eq_zero.mp ee).resolve_left (by linarith [hw q (by omega) le_rfl])
    apply regular_from_two hz (by omega) hR (H 1 le_rfl (by omega))
    change 0 ≤ gain X 2
    rcases eq_or_lt_of_le hq with h|h
    · exact (h ▸ hq0 : gain X 2 = 0).ge
    · simp [gain,H 2 (by omega) h]
  · intro H
    have Z := zeros (fun a ha haq i => H i a ha (by omega))
    have hg : gain X q = 0 := by
      have hh (i : Fin n) : X i q = 1 := H i q (by omega) (by omega)
      simp [gain,hh]
    change (∑ k ∈ Ico 1 (q+1), w k * gain X k) =
        ∑ a ∈ Ico 1 q, ∑ i, loss (t a) (X i a)
    rw [sum_Ico_succ_top (show 1 ≤ q by omega),Z.1,Z.2,hg,mul_zero,add_zero]

theorem both_of_scalar (key : OneChord) : FullOdd ∧ FullComparison :=
  both_of_short (short_of_scalar key)

end ShortChords
end

/-! ## Grid -/

/-! Appendix. All 320 × 8 × 20 tests use exact rationals. The column index
1 denotes the star test. For each comparison we certify 9/10000 extra slack. -/
namespace ShortChords.Grid
def y (i : Nat) : Rat := ((i : Rat) / 320) ^ 2
def s (i : Nat) : Rat := (11 * y i - (y i) ^ 3) / 14
def tau (k : Nat) : Rat := 4 * y (k + 1) / (5 + 4 * y (k + 1))
def x (j : Nat) : Rat := ((j : Rat) / 24) ^ 2

def envelope (k l i : Nat) : Rat :=
  let r := y k
  let R := y (k + 1)
  let a := (l : Rat)
  let C : Rat := 171 / 100
  if k = 0 then 2 * C * R / (max (y i) R) ^ 2
  else
    let u := a * y i / R
    let p := a + (if l < 8 then (u.floor : Rat) else u - 1)
    if p + 1 ≤ a / r then 2 * a * (C * a / r - p - 1) / (p * (p + 1))
    else 0

def profile (j : Nat) (z : Rat) : Rat :=
  if j = 1 then z ^ 2 + 5 * z ^ 4 / 3
  else
    let u := x j
    if z ≤ u then (1 - u) ^ 2 * z ^ 2 / (2 * u) + z ^ 4 / (14 * u ^ 3)
    else 11 * z / 7 - u - (1 - u / 2) * z ^ 2

def increment (j i : Nat) : Rat := profile j (s (i + 1)) - profile j (s i)

def lhs (k l j : Nat) : Rat :=
  ((List.range 320).map fun i => envelope k l i * increment j i).sum

def B (j : Nat) : Rat :=
  let v : Rat := (24 - (j : Rat)) / (24 + (j : Rat))
  x j - 1 + 4 * ((List.range 16).map fun d =>
    v ^ (2*d+1) / ((2*d+1 : Nat) : Rat)).sum

def rhs (k j : Nat) : Rat :=
  if j = 1 then (2 - tau k) / 3
  else B j - tau k / 2 * (1 - x j) ^ 2 - 1 / (2 * ((j : Rat) - 1) ^ 2)

def check : Bool :=
  let indices := List.range 320
  let columns := (List.range 20).map fun b => (b+1, indices.map (increment (b+1)))
  indices.all fun k =>
    (List.range 8).all fun a =>
      let row := indices.map (envelope k (a+1))
      columns.all fun col =>
        decide ((List.zipWith (· * ·) row col.2).sum + (9/10000 : Rat) < rhs k col.1)

theorem sound (h : check = true) (k l j : Nat)
    (hk : k < 320) (hl : 1 ≤ l) (hl' : l ≤ 8) (hj : 1 ≤ j) (hj' : j ≤ 20) :
    lhs k l j + 9/10000 < rhs k j := by
  obtain ⟨a, rfl⟩ : ∃ a : Nat, l = a + 1 := ⟨l-1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b : Nat, j = b + 1 := ⟨j-1, by omega⟩
  unfold check at h
  have hr := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  have hc := List.all_eq_true.mp hr a (List.mem_range.mpr (by omega))
  have hd := List.all_eq_true.mp hc _ (List.mem_map.mpr ⟨b, List.mem_range.mpr (by omega), rfl⟩)
  simpa only [List.zipWith_map, List.zipWith_self, decide_eq_true_eq, lhs] using hd
end ShortChords.Grid

/-! ## Loss -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- Integrate a derivative sign, including endpoints at which only
continuity is available. -/
theorem rises {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hc : ContinuousOn f (Set.Icc a b))
    (h : ∀ x, a < x → x < b → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) :
    f a ≤ f b := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc a b) hc ?_ ?_
    (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d,hd,_⟩ := h x hx.1 hx.2
    exact hd.differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    obtain ⟨d,hd,h₀⟩ := h x hx.1 hx.2
    rw [hd.deriv]
    exact h₀

theorem phi_deriv {x : ℝ} (hx : 0 < x) : HasDerivAt phi (1 - 1/x) x := by
  simpa only [one_div] using ((hasDerivAt_id' x).sub_const 1).sub (hasDerivAt_log hx.ne')

theorem pos_rise {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ∀ x, a ≤ x → x ≤ b → 0 < x → ∃ d : ℝ, HasDerivAt f d x ∧ 0 ≤ d) : f a ≤ f b := by
  refine rises hab ?_ (fun x hl hr => h _ hl.le hr.le (ha.trans hl))
  intro x hx
  obtain ⟨_,hd,_⟩ := h x hx.1 hx.2 (ha.trans_le hx.1)
  exact hd.continuousAt.continuousWithinAt

theorem phi_right {x : ℝ} (hx : 1 ≤ x) :
    (x-1)^2/(2*x)*(1+2*(x-1)/(3*(x+1))) ≤ phi x := by
  let F y := phi y - (y-1)^2*(5*y+1)/(6*y*(y+1))
  have H : F 1 ≤ F x := by
    refine pos_rise (by norm_num) hx ?_
    intro y _ _ hy
    refine ⟨(y-1)^4/(6*y^2*(y+1)^2),?_,by positivity⟩
    have d := hasDerivAt_id' y
    convert (phi_deriv hy).sub (((((d.sub_const 1).pow 2).mul
      ((d.const_mul 5).add_const 1))).div ((d.const_mul 6).mul (d.add_const 1)) (by dsimp; positivity)) using 1
    norm_num
    field_simp
    ring
  have ha : F 1 = 0 := by norm_num [F,phi]
  rw [ha] at H
  have hp := lt_of_lt_of_le zero_lt_one hx
  convert sub_nonneg.mp H using 1
  field_simp
  ring

theorem phi_left {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1) :
    (x-1)^2/(2*x)*(1+(x-1)/(3*x)) ≤ phi x := by
  let F y := (y-1)^2*(4*y-1)/(6*y^2) - phi y
  have H : F x ≤ F 1 := by
    refine pos_rise hx hx' ?_
    intro y _ hu hy
    refine ⟨(1-y)^3/(3*y^3),?_,div_nonneg (pow_nonneg (by linarith) _) (by positivity)⟩
    have d := hasDerivAt_id' y
    convert (((((d.sub_const 1).pow 2).mul
      ((d.const_mul 4).sub_const 1))).div ((d.pow 2).const_mul 6) (by dsimp; positivity)).sub
        (phi_deriv hy) using 1
    norm_num
    field_simp
    ring
  have ha : F 1 = 0 := by norm_num [F,phi]
  rw [ha] at H
  convert sub_nonpos.mp H using 1
  field_simp
  ring

theorem phi_upper {x : ℝ} (hx : 0 < x) :
    phi x ≤ (x-1)^2/(2*min 1 x) := by
  rcases le_total x 1 with h|h
  · rw [min_eq_right h]
    let F y := phi y - (y-1)^2/(2*y)
    have H : F x ≤ F 1 := by
      refine pos_rise hx h ?_
      intro y _ _ hy
      refine ⟨(y-1)^2/(2*y^2),?_,by positivity⟩
      have d := hasDerivAt_id' y
      convert (phi_deriv hy).sub ((((d.sub_const 1).pow 2)).div (d.const_mul 2)
        (by dsimp; positivity)) using 1
      norm_num
      field_simp
      ring
    rw [show F 1=0 by norm_num [F,phi]] at H
    exact sub_nonpos.mp H
  · rw [min_eq_left h,mul_one]
    let F y := (y-1)^2/2 - phi y
    have H : F 1 ≤ F x := by
      refine pos_rise (by norm_num) h ?_
      intro y _ _ hy
      refine ⟨(y-1)^2/y,?_,by positivity⟩
      convert ((((hasDerivAt_id' y).sub_const 1).pow 2).div_const 2).sub (phi_deriv hy) using 1
      norm_num
      field_simp
    rw [show F 1=0 by norm_num [F,phi]] at H
    exact sub_nonneg.mp H

theorem loss_left {x t : ℝ} (hx : 5/7 ≤ x) (hx' : x ≤ 1) (ht : t ≤ 4/9) :
    (x-1)^2/(2*x)*((2-t)/3+3/100) ≤ loss t x := by
  have hp : 0 < x := by linarith
  have H : (2-t)/3+3/100 ≤ 1+(x-1)/(3*x)-t*x := by
    have H' : (2-4/9)/3+3/100 ≤ 1+(x-1)/(3*x)-(4/9)*x := by
      field_simp
      linarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),hx,hx']
    linarith only [H',mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ x-1/3 by linarith)]
  refine (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (x-1)^2/(2*x))).trans ?_
  unfold loss
  rw [mul_sub,show (x-1)^2/(2*x)*(t*x)=t/2*(x-1)^2 by field_simp]
  exact sub_le_sub (phi_left hp hx') le_rfl

theorem loss_right {x t : ℝ} (hx : 1 ≤ x) (ht : t ≤ 1/(1+x)) :
    (x-1)^2/(2*x)*((2-t)/3) ≤ loss t x := by
  have hp : 0 < x := by linarith
  have H : (2-t)/3 ≤ 1+2*(x-1)/(3*(x+1))-t*x := by
    have E : 1+2*(x-1)/(3*(x+1))-t*x =
        (2-t)/3 + (x-1/3)*(1/(1+x)-t) := by
      rw [add_comm 1 x]
      field_simp
      ring
    rw [E]
    exact le_add_of_nonneg_right (mul_nonneg (by linarith) (sub_nonneg.mpr ht))
  refine (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (x-1)^2/(2*x))).trans ?_
  unfold loss
  rw [mul_sub,show (x-1)^2/(2*x)*(t*x)=t/2*(x-1)^2 by field_simp]
  exact sub_le_sub (phi_right hx) le_rfl

end ShortChords
end

/-! ## Interpolation -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- The extra node shortens the last interval. -/
def node (j : ℕ) : ℝ := if j = 21 then 5/7 else ((j:ℝ)/24)^2
def pivot (j : ℕ) : ℝ := j*((j:ℝ)+1)/576
def tangent (t c x : ℝ) := loss t c + (x-c)*(1-1/c-t*(c-1))
def ChordConvex (E : ℝ → ℝ) : Prop :=
  ∀ a b l r : ℝ, 0 ≤ l → 0 ≤ r → l+r=1 → E (l*a+r*b) ≤ l*E a+r*E b

theorem node_bounds {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ 20) :
    0 < node j ∧ node j ≤ 5/7 := by
  rw [node, if_neg (by omega : j ≠ 21)]
  have h : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
  have h' : (j:ℝ) ≤ 20 := by exact_mod_cast hj'
  exact ⟨by positivity,by nlinarith⟩

theorem tangent_gap {x c : ℝ} (t : ℝ) (hx : 0 < x) (hc : 0 < c) :
    loss t x - tangent t c x = phi (x/c) - t/2*(x-c)^2 := by
  unfold tangent loss phi
  rw [log_div hx.ne' hc.ne']
  have he : c * (1/c) = 1 := by field_simp
  linear_combination -he

theorem tangent_below {x c t : ℝ} (hx : 0 < x) (hc : 0 < c)
    (hx' : x ≤ 1) (hc' : c ≤ 1) (ht : t ≤ 4/9) :
    tangent t c x ≤ loss t x := by
  by_cases he : x=c
  · simp [he,tangent]
  have h : t*c^2 ≤ 1/(1+x/c) := by
    rw [le_div_iff₀ (by positivity)]
    rw [show t*c^2*(1+x/c) = t*(c^2+c*x) by field_simp]
    have h₁ : c^2+c*x ≤ 2 := by nlinarith [mul_le_mul_of_nonneg_left hx' hc.le]
    linarith [mul_le_mul_of_nonneg_right ht (show 0≤c^2+c*x by positivity)]
  have H := loss_pos (div_pos hx hc) (mt (div_eq_one_iff_eq hc.ne').mp he) h
  unfold loss at H
  rw [← sub_nonneg,tangent_gap _ hx hc,
    show t/2*(x-c)^2 = t*c^2/2*(x/c-1)^2 by field_simp]
  exact H.le

theorem tangent_error {x c t j : ℝ} (hc : 0 < c) (hj : 0 < j) (ht : 0 ≤ t)
    (h₁ : c*j ≤ x*(j+1)) (h₂ : x*j ≤ c*(j+1)) :
    loss t x - tangent t c x ≤ 1/(2*j^2) := by
  have hx : 0 < x := pos_of_mul_pos_left (lt_of_lt_of_le (mul_pos hc hj) h₁) (by positivity)
  have h₃ : j/(j+1) ≤ x/c := (div_le_div_iff₀ (by positivity) hc).mpr (by linarith)
  have h₄ : x/c ≤ (j+1)/j := (div_le_div_iff₀ hc hj).mpr (by linarith)
  rw [tangent_gap _ hx hc]
  refine (sub_le_self _ (by positivity)).trans ((phi_upper (div_pos hx hc)).trans ?_)
  generalize x/c = y at *
  have hy : 0 < y := lt_of_lt_of_le (by positivity) h₃
  rcases le_total 1 y with h|h
  · rw [min_eq_left h]
    rw [le_div_iff₀ hj] at h₄
    field_simp
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hj.le (sub_nonneg.mpr h))
      (show j*(y-1) ≤ 1 by linarith) 2]
  · rw [min_eq_right h]
    rw [div_le_iff₀ (by positivity)] at h₃
    field_simp
    nlinarith only [pow_le_pow_left₀ (mul_nonneg hj.le (sub_nonneg.mpr h))
      (show j*(1-y) ≤ y by linarith) 2,mul_le_mul_of_nonneg_left h hy.le]

theorem interpolate {E : ℝ → ℝ} (hE : ChordConvex E) {x a b c t : ℝ}
    (h₁ : a ≤ x) (h₂ : x ≤ b) (hx : 0<x) (hx' : x ≤ 1)
    (hc : 0<c) (hc' : c ≤ 1) (ht : t ≤ 4/9)
    (ha : E a < tangent t c a) (hb : E b < tangent t c b) : E x < loss t x := by
  refine lt_of_lt_of_le ?_ (tangent_below hx hc hx' hc' ht)
  rcases eq_or_lt_of_le h₁ with e|h
  · exact e ▸ ha
  have hd : 0 < b-a := by linarith
  let l := (b-x)/(b-a)
  let r := (x-a)/(b-a)
  have hl : 0 ≤ l := div_nonneg (by linarith) hd.le
  have hr : 0 < r := div_pos (by linarith) hd
  have hs : l+r=1 := by unfold l r; field_simp; ring
  have he : l*a+r*b=x := by unfold l r; field_simp; ring
  have H := hE a b l r hl hr.le hs
  rw [he] at H
  refine H.trans_lt ((add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le hl)
    (mul_lt_mul_of_pos_left hb hr)).trans_eq ?_)
  unfold tangent
  rw [← he]
  linear_combination (loss t c - c*(1-1/c-t*(c-1))) * hs

def Inputs (E : ℝ → ℝ) (t : ℝ) : Prop :=
  E 0 ≤ 43/10 ∧ ∀ j : ℕ, 2 ≤ j → j ≤ 21 →
    E (node j) < loss t (node j) - 1/(2*((j:ℝ)-1)^2)

theorem intercept {t : ℝ} (ht : t ≤ 4/9) :
    43/10 < tangent t (node 2) 0 := by
  have H := sum_range_le_log_div (x:=11/13) (by norm_num) (by norm_num) 7
  norm_num [sum_range_succ] at H
  have he : node 2 = ((12:ℝ)⁻¹)^2 := by norm_num [node]
  unfold tangent loss phi
  rw [he, log_pow, log_inv]
  norm_num
  linarith

theorem node_step (j : ℕ) (hj : 2 ≤ j) (hj' : j ≤ 20) :
    0 < pivot j ∧ pivot j ≤ 1 ∧
    pivot j * j ≤ node j * (j+1) ∧ node j * j ≤ pivot j * (j+1) ∧
    pivot j * j ≤ node (j+1) * (j+1) ∧ node (j+1) * j ≤ pivot j * (j+1) := by
  by_cases e : j = 20
  · subst j
    norm_num [pivot,node]
  have h : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
  have h' : (j:ℝ)≤20 := by exact_mod_cast hj'
  unfold pivot node
  rw [if_neg (by omega : j ≠ 21),if_neg (by omega : j+1 ≠ 21)]
  push_cast
  refine ⟨by positivity,by nlinarith,?_,?_,?_,?_⟩ <;> nlinarith

theorem below_nodes {E : ℝ → ℝ} {x t : ℝ}
    (hE : ChordConvex E) (h : Inputs E t) (ht₀ : 0 ≤ t) (ht : t ≤ 4/9)
    (hx : 0<x) (hx' : x ≤ 5/7) : E x < loss t x := by
  have H (m : ℕ) (hm : 2 ≤ m) (hm' : m ≤ 21) (hh : x ≤ node m) : E x < loss t x := by
    induction m, hm using Nat.le_induction with
    | base =>
      obtain ⟨hp,hl⟩ := node_bounds (j:=2) le_rfl (by decide)
      apply interpolate hE hx.le hh hx (by linarith) hp (by linarith) ht
        (h.1.trans_lt (intercept ht))
      simpa only [tangent, sub_self, zero_mul, add_zero] using
        (h.2 2 le_rfl (by decide)).trans_le (sub_le_self _ (by positivity))
    | succ j hj ih =>
      rcases le_total x (node j) with hl|hl
      · exact ih (by omega) hl
      have hj' : j ≤ 20 := by omega
      obtain ⟨hp,hp',ha,hb,hc,hd⟩ := node_step j hj hj'
      have h₂ : (2:ℝ) ≤ j := by exact_mod_cast hj
      have h₀ : (0:ℝ) < j := by linarith
      refine interpolate hE hl hh hx (by linarith) hp hp' ht ?_ ?_
      · have hj₁ : 0 < (j:ℝ)-1 := by linarith
        have hbnd : (1:ℝ)/(2*(j:ℝ)^2) ≤ 1/(2*((j:ℝ)-1)^2) :=
          one_div_le_one_div_of_le (by positivity)
            (by nlinarith)
        linarith only [h.2 j hj (by omega), (tangent_error hp h₀ ht₀ ha hb).trans hbnd]
      · have hn := h.2 (j+1) (by omega) hm'
        rw [Nat.cast_add_one,add_sub_cancel_right] at hn
        linarith only [hn,tangent_error hp h₀ ht₀ hc hd]
  exact H 21 (by decide) le_rfl (by simpa [node])

end ShortChords
end

/-! ## Moment -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

variable {N : ℝ} {a q : ℕ} {L : ℕ → ℝ}

theorem count_tails (L : ℕ → ℝ) (a q : ℕ) :
    (∑ k ∈ Ico (a+1) (q+1), L k * ((k-a:ℕ):ℝ)) =
    ∑ p ∈ Ico a q, ∑ k ∈ Ico (p+1) (q+1), L k := by
  calc
    _ = ∑ k ∈ Ico (a+1) (q+1), ∑ p ∈ Ico a q, if p < k then L k else 0 := by
      refine sum_congr rfl fun k hk => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp hk
      have hh : (Ico a q).filter (fun p => p < k) = Ico a k := by
        ext p
        simp
        omega
      rw [← sum_filter,hh,sum_const,Nat.card_Ico,nsmul_eq_mul,mul_comm]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p hp => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp hp
      have hh : (Ico (a+1) (q+1)).filter (fun k => p < k) = Ico (p+1) (q+1) := by
        ext k
        simp
        omega
      rw [← sum_filter,hh]

theorem first_moment (hN : 0 < N) (ha : 1 ≤ a) (haq : a < q) (hb : TailBound N q a L) :
    (∑ k ∈ Ico (a+1) (q+1), L k * ((k-a:ℕ):ℝ)) ≤ 2*(171/100)*N := by
  let F (i : ℕ) : ℝ := -(2*a*(171/100)*N)/(i:ℝ)
  rw [count_tails]
  have H (p : ℕ) (hp : p ∈ Ico a q) :
      ∑ k ∈ Ico (p+1) (q+1), L k ≤ F (p+1) - F p := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hp
    have hp₀ : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
    apply (hb p hl hu).trans
    unfold F
    rw [Nat.cast_add_one]
    field_simp
    linarith [Nat.cast_nonneg (α:=ℝ) a, mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) hp₀.le]
  have h := sum_le_sum H
  rw [sum_Ico_sub F haq.le] at h
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (show 0<a by omega)
  have he : F a = -(2*(171/100)*N) := by unfold F; field_simp
  rw [he] at h
  have hn : F q ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  linarith

def total (N : ℝ) (q a : ℕ) (L : ℕ → ℝ) (x : ℝ) :=
  ∑ k ∈ Ico (a+1) (q+1), L k * cost ((k-a:ℕ)*step N) x

theorem at_zero (hN : 0 < N) (hqN : (q:ℝ) ≤ N) (ha : 1 ≤ a) (haq : a < q)
    (hL : ∀ k, a < k → k ≤ q → 0 ≤ L k) (hb : TailBound N q a L) :
    total N q a L 0 ≤ 43/10 := by
  have hπ := pi_pos
  have hst := step_pos hN
  calc
    _ ≤ ∑ k ∈ Ico (a+1) (q+1), L k * ((k-a:ℕ):ℝ) * (π/2*step N) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hl,hr⟩ := mem_Ico.mp hk
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hL k hl (by omega))
      let u := ((k-a:ℕ):ℝ)*step N
      have hu : 0 ≤ u := by unfold u; positivity
      have hu' : u ≤ π/4 := angle_le hN (le_trans (by exact_mod_cast (show k-a ≤ q by omega)) hqN)
      obtain ⟨v,hv,he,_⟩ := attained u 0
      rw [he,score,zero_mul,zero_add]
      exact (mul_le_mul (by linarith [hv.2] : v-u ≤ π/2) (sin_le hu)
        (sin_nonneg_of_nonneg_of_le_pi hu (by linarith)) (by positivity)).trans_eq (by unfold u; ring)
    _ ≤ 2*(171/100)*N*(π/2*step N) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (first_moment hN ha haq hb) (by positivity)
    _ ≤ _ := by
      unfold step
      field_simp
      nlinarith [pi_lt_d2]

end ShortChords
end

/-! ## Bridge -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

theorem rat_sum (m : ℕ) (f : ℕ → ℚ) :
    (((List.range m).map f).sum : ℝ) = ∑ i ∈ range m, (f i : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ,List.map_append,List.sum_append,Rat.cast_add,ih,sum_range_succ]
    simp

theorem grid_B {j : ℕ} (hj : 2 ≤ j) (hj' : j ≤ 20) :
    (Grid.B j : ℝ) ≤ phi (node j) := by
  have hp : (0:ℝ) < j := by exact_mod_cast (show 0<j by omega)
  have hl : (j:ℝ) ≤ 20 := by exact_mod_cast hj'
  let v : ℝ := (24-(j:ℝ))/(24+j)
  have hv : 0 ≤ v := div_nonneg (by linarith) (by positivity)
  have hv' : v < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have H := sum_range_le_log_div hv hv' 16
  have he : (1+v)/(1-v) = ((j:ℝ)/24)⁻¹ := by
    rw [div_eq_iff (by linarith : 1-v ≠ 0)]
    unfold v
    field_simp
    ring
  rw [he, log_inv] at H
  unfold Grid.B Grid.x phi node
  rw [if_neg (by omega : j≠21),log_pow,Rat.cast_add,Rat.cast_mul,rat_sum]
  push_cast
  unfold v at H
  linarith only [H]

theorem grid_lt (cert : Grid.check = true) {k l j : ℕ}
    (hk : k < 320) (hl : 1 ≤ l) (hl' : l ≤ 8) (hj : 1 ≤ j) (hj' : j ≤ 20) :
    (Grid.lhs k l j : ℝ) < (Grid.rhs k j : ℝ) := by
  apply Rat.cast_lt.mpr
  exact lt_trans (lt_add_of_pos_right _ (by norm_num)) (Grid.sound cert k l j hk hl hl' hj hj')

theorem rhs_bound {k j : ℕ} {t : ℝ} (hj : 2 ≤ j) (hj' : j ≤ 20) (ht : t ≤ (Grid.tau k : ℝ)) :
    (Grid.rhs k j : ℝ) ≤ loss t (node j) - 1/(2*((j:ℝ)-1)^2) := by
  have hx : (Grid.x j : ℝ) = node j := by
    rw [node,if_neg (by omega : j≠21)]
    unfold Grid.x
    push_cast
    rfl
  unfold Grid.rhs loss
  rw [if_neg (by omega : j≠1)]
  push_cast
  rw [hx]
  linarith only [grid_B hj hj',mul_le_mul_of_nonneg_right ht (sq_nonneg (node j - 1))]

def star (s : ℝ) := s^2+5*s^4/3
def small (x z : ℝ) := if z ≤ x then (1-x)^2*z^2/(2*x)+z^4/(14*x^3)
  else 11*z/7-x-(1-x/2)*z^2
def profileR (j : ℕ) (z : ℝ) := if j=1 then star z else small (node j) z

def StarBound : Prop := ∀ u x : ℝ, 0<u → u≤π/4 → 5/7 ≤ x → x≠1 →
  2*x*cost u x ≤ star (sin u)*(x-1)^2
def SmallBound : Prop := ∀ u x : ℝ, 0<u → u≤π/4 → 0<x → x≤5/7 →
  cost u x ≤ small x (sin u)
def row (N : ℝ) (q a : ℕ) (L : ℕ → ℝ) (j : ℕ) :=
  ∑ r ∈ Ico (a+1) (q+1), L r * profileR j (sn N (r-a))
def GridTransfer : Prop :=
  ∀ (N : ℝ) (q a : ℕ) (L : ℕ → ℝ), 0 < N → (q:ℝ) ≤ N → 1 ≤ a → a < q →
    (∀ r, a < r → r ≤ q → 0 ≤ L r) → TailBound N q a L →
    ∃ k : ℕ, k < 320 ∧ 4*a/(5*N+4*a) ≤ (Grid.tau k : ℝ) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ 20 → row N q a L j ≤ (Grid.lhs k (min a 8) j : ℝ)

theorem cost_convex (u : ℝ) : ChordConvex (cost u) := by
  intro a b l r hl hr hs
  obtain ⟨v,hv,he,_⟩ := attained u (l*a+r*b)
  rw [he]
  refine le_trans (b:= l*score u a v+r*score u b v) ?_
    (add_le_add (mul_le_mul_of_nonneg_left (score_le hv) hl)
      (mul_le_mul_of_nonneg_left (score_le hv) hr))
  unfold score
  exact le_of_eq (by linear_combination -(v-u)*sin u * hs)

theorem total_convex {q a : ℕ} {L : ℕ → ℝ} (N : ℝ)
    (hL : ∀ k, a < k → k ≤ q → 0 ≤ L k) : ChordConvex (total N q a L) := by
  intro b c l r hl hr hs
  unfold total
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k hk => ?_
  obtain ⟨hl',hr'⟩ := mem_Ico.mp hk
  exact (mul_le_mul_of_nonneg_left (cost_convex _ b c l r hl hr hs)
    (hL k hl' (by omega))).trans_eq (by ring)

theorem scalar_of_tests (A : StarBound) (B : SmallBound) (C : GridTransfer)
    (cert : Grid.check = true) : OneChord := by
  intro N t x a q L hN hqN ha haq hL hb hx hx' ht₀ ht ht'
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (show 0<a by omega)
  have haN : (a:ℝ) ≤ N := le_trans (by exact_mod_cast haq.le) hqN
  have ht₁ : t ≤ 4/9 := ht.trans ((div_le_iff₀ (by positivity)).mpr (by linarith))
  obtain ⟨k,hk,hτ,hrow⟩ := C N q a L hN hqN ha haq hL hb
  have H (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 20) :
      row N q a L j < (Grid.rhs k j : ℝ) :=
    (hrow j hj hj').trans_lt (grid_lt cert hk (by omega) (by omega) hj hj')
  have hstar : row N q a L 1 < (2-t)/3 := by
    have H₁ := H 1 le_rfl (by decide)
    rw [Grid.rhs, if_pos rfl] at H₁
    push_cast at H₁
    linarith only [H₁, ht, hτ]
  have angle (r : ℕ) (hl : a+1 ≤ r) (hr : r < q+1) :
      0 < ((r-a:ℕ):ℝ)*step N ∧ ((r-a:ℕ):ℝ)*step N ≤ π/4 :=
    ⟨mul_pos (by exact_mod_cast (show 0<r-a by omega)) (step_pos hN),
      angle_le hN (le_trans (by exact_mod_cast (show r-a≤q by omega)) hqN)⟩
  have above (y : ℝ) (hy : 5/7 ≤ y) (hy' : y ≠ 1) :
      total N q a L y < (y-1)^2/(2*y)*((2-t)/3) := by
    have hp : 0 < y := by linarith
    have hz : (y-1)^2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hy')
    refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left hstar
      (div_pos (lt_of_le_of_ne (sq_nonneg _) hz.symm) (by positivity)))
    unfold row total
    rw [mul_sum]
    refine sum_le_sum fun r hr => ?_
    obtain ⟨hl,hu⟩ := mem_Ico.mp hr
    obtain ⟨hu₁,hu₂⟩ := angle r hl hu
    rw [profileR,if_pos rfl,mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (hL r hl (by omega))
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    unfold sn
    linarith only [A _ y hu₁ hu₂ hy hy']
  rcases le_total (5/7) x with h|h
  · apply (above x h hx').trans_le
    rcases le_total 1 x with h'|h'
    · exact loss_right h' ht'
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) (loss_left h h' ht₁)
  apply below_nodes (total_convex N hL) _ ht₀ ht₁ hx h
  refine ⟨at_zero hN hqN ha haq hL hb,?_⟩
  intro j hj hj'
  by_cases e : j = 21
  · subst j
    rw [node, if_pos rfl]
    have h₁ := above (5/7) le_rfl (by norm_num)
    have h₂ := loss_left (x:=5/7) le_rfl (by norm_num) ht₁
    norm_num
    linarith only [h₁,h₂]
  have hj₂ : j ≤ 20 := by omega
  refine lt_of_le_of_lt ?_ ((H j (by omega) hj₂).trans_le (rhs_bound hj hj₂ (ht.trans hτ)))
  refine sum_le_sum fun r hr => ?_
  obtain ⟨hl,hu⟩ := mem_Ico.mp hr
  obtain ⟨hu₁,hu₂⟩ := angle r hl hu
  obtain ⟨h₁,h₂⟩ := node_bounds hj hj₂
  rw [profileR,if_neg (by omega : j≠1)]
  exact mul_le_mul_of_nonneg_left (B _ _ hu₁ hu₂ h₁ h₂) (hL r hl (by omega))

theorem both_of_tests (A : StarBound) (B : SmallBound) (C : GridTransfer)
    (cert : Grid.check = true) : FullOdd ∧ FullComparison :=
  both_of_scalar (scalar_of_tests A B C cert)

end ShortChords
end

/-! ## Curvature -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- The arc-sine curvature lies below the secant in the squared argument. -/
theorem curve_secant {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hv' : v < 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (h : u ≤ w*v) :
    1/√(1-u^2) ≤ 1-w^2+w^2*(1/√(1-v^2)) := by
  have hu' := h.trans_lt ((mul_le_of_le_one_left hv hw').trans_lt hv')
  let a := √(1-u^2)
  let b := √(1-v^2)
  have ha : 0 < a := sqrt_pos.2 (by nlinarith)
  have hb : 0 < b := sqrt_pos.2 (by nlinarith)
  have ea : a^2 = 1-u^2 := sq_sqrt (by nlinarith)
  have eb : b^2 = 1-v^2 := sq_sqrt (by nlinarith)
  let l := w^2
  have hl : 0 ≤ l := sq_nonneg _
  have hr : 0 ≤ 1-l := by unfold l; nlinarith
  have ht : 0 ≤ l*(1-l)*(1-b)^2 := by positivity
  have h₀ : (1-l+l*b)^2 ≤ a^2 := by
    have H : u^2 ≤ l * v^2 := by
      unfold l
      rw [← mul_pow]
      exact pow_le_pow_left₀ hu h 2
    linarith only [ea,ht,H,congrArg (fun x => l*x) eb]
  have h₁ : 1-l+l*b ≤ a := by nlinarith
  change 1/a ≤ 1-l+l*(1/b)
  field_simp
  linarith only [ht,mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (1-l)*b+l by positivity)]

def arcCap (s p v : ℝ) :=
  (cos (arcsin (s+p*v)) - cos (arcsin s) + (s+p*v)*(arcsin (s+p*v)-arcsin s))/p^2
def slope (s p v : ℝ) := (arcsin (s+p*v)-arcsin s)/p
theorem cap_derivs {s p v : ℝ} (hp : p ≠ 0) (h₁ : 0 ≤ s+p*v) (h₂ : s+p*v < 1) :
    HasDerivAt (arcCap s p) (slope s p v) v ∧
    HasDerivAt (slope s p) (1/√(1-(s+p*v)^2)) v := by
  have d := ((hasDerivAt_id' v).const_mul p).const_add s
  have e := (hasDerivAt_arcsin (x:=s+p*v) (by linarith) h₂.ne).comp v d
  constructor
  · convert (((e.cos.sub_const (cos (arcsin s))).add
      (d.mul (e.sub_const (arcsin s)))).div_const (p^2)) using 1
    simp only [slope,Function.comp_apply,sin_arcsin (by linarith : -1 ≤ s+p*v) h₂.le]
    field_simp
    ring
  · convert (e.sub_const (arcsin s)).div_const p using 1
    field_simp

theorem segment_bounds {s p v : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hp : 0 ≤ s+p) (hp' : s+p ≤ 1) (hv : 0 ≤ v) (hv' : v < 1) :
    0 ≤ s+p*v ∧ s+p*v < 1 := by
  constructor
  · nlinarith
  · linarith [mul_pos (sub_pos.mpr hs') (sub_pos.mpr hv'),mul_le_mul_of_nonneg_right hp' hv]

/-- Compare the two second derivatives on the open interval. We only need
continuity at 1, so the endpoint singularity needs no separate estimate. -/
theorem cap_control {s p S w : ℝ} (hs : 0 ≤ s) (hs' : s < 1)
    (hp : 0 ≤ s+p) (hp' : s+p ≤ w) (hne : p ≠ 0) (hS : 0 ≤ S) (hS' : S < 1)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (h : s ≤ w*S) :
    arcCap s p 1 ≤ (1-w^2)/2 + w^2 * arcCap S (1-S) 1 := by
  let P := 1-S
  have he : S+P = 1 := by unfold P; ring
  have hn : P ≠ 0 := (sub_pos.mpr hS').ne'
  let F (v : ℝ) := (1-w^2)*v^2/2 + w^2 * arcCap S P v - arcCap s p v
  let D (v : ℝ) := (1-w^2)*v + w^2 * slope S P v - slope s p v
  have hD (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) : 0 ≤ D t := by
    have H : D 0 ≤ D t := by
      refine rises ht ?_ ?_
      · unfold D slope
        fun_prop
      intro v hv hvt
      have hv' := hvt.trans_le ht'
      obtain ⟨hl,hr⟩ := segment_bounds hs hs' hp (hp'.trans hw') hv.le hv'
      obtain ⟨hl',hr'⟩ := segment_bounds hS hS' (by linarith : 0 ≤ S+P) he.le hv.le hv'
      have h₀ : s+p*v ≤ w*(S+P*v) := by
        unfold P
        linarith only [mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hv'.le),
          mul_le_mul_of_nonneg_right hp' hv.le]
      have d := (((hasDerivAt_id' v).const_mul (1-w^2)).add
        ((cap_derivs hn hl' hr').2.const_mul (w^2))).sub (cap_derivs hne hl hr).2
      refine ⟨_,d,?_⟩
      simpa only [mul_one] using sub_nonneg.mpr (curve_secant hl hl' hr' hw hw' h₀)
    simpa [D,slope] using H
  have H : F 0 ≤ F 1 := by
    refine rises zero_le_one ?_ ?_
    · unfold F arcCap
      fun_prop
    intro v hv hv'
    obtain ⟨hl,hr⟩ := segment_bounds hs hs' hp (hp'.trans hw') hv.le hv'
    obtain ⟨hl',hr'⟩ := segment_bounds hS hS' (by linarith : 0 ≤ S+P) he.le hv.le hv'
    refine ⟨D v,?_,hD v hv.le hv'.le⟩
    convert (((((hasDerivAt_id' v).pow 2).const_mul (1-w^2)).div_const 2).add
      ((cap_derivs hn hl' hr').1.const_mul (w^2))).sub (cap_derivs hne hl hr).1 using 1
    unfold D
    norm_num
    ring
  have h₀ : F 0 = 0 := by simp [F,arcCap]
  rw [h₀] at H
  simpa only [one_pow,mul_one] using sub_nonneg.mp H

end ShortChords
end

/-! ## Pointwise -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- Concavity of cosine locates the optimum even if it is an endpoint. -/
theorem at_stationary {u x : ℝ} (hx : 0 < x) (h₀ : 0 ≤ sin u) (h : sin u ≤ x) :
    cost u x ≤ score u x (arcsin (sin u / x)) := by
  obtain ⟨v,hv,he,_⟩ := attained u x
  have hh : 0 ≤ sin u/x := div_nonneg h₀ hx.le
  have hl : sin u/x ≤ 1 := (div_le_one hx).2 h
  have hm := cosine_tangent (u:=arcsin (sin u/x))
    ⟨arcsin_nonneg.mpr hh,arcsin_le_pi_div_two _⟩ hv
  rw [score,sin_arcsin (by linarith) hl] at hm
  rw [he]
  unfold score
  field_simp at hm
  linarith

theorem at_endpoint {u x : ℝ} (hx : 0 < x) (h : x ≤ sin u) :
    cost u x ≤ score u x (π/2) := by
  obtain ⟨v,hv,he,_⟩ := attained u x
  have hm := cosine_tangent (u:=π/2) ⟨pi_div_two_pos.le,le_rfl⟩ hv
  rw [score,sin_pi_div_two] at hm
  rw [he]
  unfold score
  linarith only [mul_nonpos_of_nonneg_of_nonpos hx.le hm,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv.2)]

theorem short_sine {u : ℝ} (hu : 0 < u) (hu' : u ≤ π/4) :
    0 < sin u ∧ sin u ≤ sin (π/4) ∧ sin (π/4) < 5/7 := by
  have hh := pi_pos
  refine ⟨sin_pos_of_pos_of_lt_pi hu (by linarith),
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hu', ?_⟩
  rw [sin_pi_div_four]
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem top_cap : arcCap (sin (π/4)) (1-sin (π/4)) 1 ≤ 11/12 := by
  let S := sin (π/4)
  have he : S^2 = 1/2 := by
    unfold S
    rw [sin_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hs : S < 707107/1000000 := by nlinarith
  have hp : 0 < 1-S := by linarith
  change arcCap S (1-S) 1 ≤ _
  rw [arcCap,mul_one,add_sub_cancel,arcsin_one,cos_pi_div_two,
    show arcsin S = π/4 from arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos]),
    show cos (π/4) = S by rw [cos_pi_div_four]; exact sin_pi_div_four.symm]
  rw [div_le_iff₀ (by positivity)]
  linarith [pi_lt_d6]

theorem star_bound : StarBound := by
  intro u x hu hu' hx hne
  obtain ⟨hs,hs',hS⟩ := short_sine hu hu'
  let s := sin u
  let S := sin (π/4)
  let p := s/x-s
  have hs₀ : 0 < s := hs
  have hS₀ : 0 < S := hs.trans_le hs'
  have hx₀ : 0 < x := by linarith
  have hx₁ : S ≤ x := hS.le.trans hx
  have hs₁ : s ≤ S := hs'
  have hS₁ : S < 1 := lt_trans hS (by norm_num)
  have he : S^2 = 1/2 := by
    unfold S
    rw [sin_pi_div_four]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have hsp : s+p=s/x := by unfold p; ring
  have hp : p ≠ 0 := by
    intro e
    have H : s/x=s := sub_eq_zero.mp e
    have H' := (div_eq_iff hx₀.ne').mp H
    exact hne (mul_left_cancel₀ hs₀.ne' (by linarith : s*x=s*1))
  have hw : (s/S)^2 = 2*s^2 := by rw [div_pow,he]; ring
  have H := cap_control (s:=s) (p:=p) hs₀.le (hs₁.trans_lt hS₁)
    (by rw [hsp]; positivity) (show s+p ≤ s/S by rw [hsp]; gcongr)
    hp hS₀.le hS₁ (by positivity) ((div_le_one hS₀).mpr hs₁)
    (by rw [div_mul_cancel₀ _ hS₀.ne'])
  have hf : arcCap s p 1 ≤ 1/2+5*s^2/6 := by
    rw [hw] at H
    linarith only [H,mul_le_mul_of_nonneg_left top_cap (sq_nonneg s)]
  have hm : cost u x ≤ x*p^2*arcCap s p 1 := by
    apply (at_stationary hx₀ hs.le (hs₁.trans hx₁)).trans
    have har : arcsin s = u := arcsin_sin (by linarith [pi_pos]) (by linarith [pi_pos])
    rw [arcCap,mul_one,hsp,har,score]
    change x*(cos (arcsin (s/x))-cos u)+(arcsin (s/x)-u)*s ≤ _
    field_simp
    linarith
  have H' := hm.trans (mul_le_mul_of_nonneg_left hf (show 0 ≤ x*p^2 by positivity))
  apply (mul_le_mul_of_nonneg_left H' (show 0 ≤ 2*x by positivity)).trans_eq
  change _ = star s * (x-1)^2
  unfold p star
  field_simp
  ring

theorem correction {u x : ℝ} (hu : 0 < u) (hu' : u ≤ π/4) (hx : x ≤ 1) :
    (1-x/2)*(sin u)^2 ≤ x*(cos u-1)+u*sin u := by
  let f y := cos y-1+y*sin y-(sin y)^2/2
  have H : f 0 ≤ f u := by
    refine rises hu.le ?_ ?_
    · unfold f
      fun_prop
    intro v hv hv'
    refine ⟨(v-sin v)*cos v,?_,mul_nonneg (sub_nonneg.mpr (sin_le hv.le))
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],by linarith [pi_pos]⟩)⟩
    convert (((hasDerivAt_cos v).sub_const 1).add
      ((hasDerivAt_id' v).mul (hasDerivAt_sin v))).sub
      (((hasDerivAt_sin v).pow 2).div_const 2) using 1
    norm_num
    ring
  have H' : (sin u)^2/2 + cos u - 1 ≤ 0 := by
    nlinarith [sin_sq_add_cos_sq u]
  simp only [f,cos_zero,sin_zero] at H
  linarith only [H,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hx) H']

theorem small_cap {d : ℝ} (hd : 0 < d) (hd' : d ≤ 1) :
    cos (arcsin d)-1+d*arcsin d ≤ d^2*(1/2+d^2/14) := by
  have h := cap_control (s:=0) (p:=d) (S:=0) (w:=d)
    le_rfl zero_lt_one (by linarith) (by linarith) hd.ne'
    le_rfl zero_lt_one hd.le hd' (by simp)
  have he : arcCap 0 (1-0) 1 ≤ 1/2+1/14 := by
    norm_num [arcCap]
    linarith [pi_lt_d6]
  have H : arcCap 0 d 1 ≤ 1/2+d^2/14 := by
    linarith only [h,mul_le_mul_of_nonneg_left he (sq_nonneg d)]
  simp only [arcCap,mul_one,zero_add,arcsin_zero,cos_zero,sub_zero] at H
  rw [mul_comm (d^2)]
  exact (div_le_iff₀ (by positivity)).mp H

theorem small_bound : SmallBound := by
  intro u x hu hu' hx hx'
  obtain ⟨hs,_,_⟩ := short_sine hu hu'
  have hc := correction hu hu' (show x ≤ 1 by linarith)
  unfold small
  split_ifs with h
  · have H := small_cap (div_pos hs hx) ((div_le_one hx).mpr h)
    have H' := mul_le_mul_of_nonneg_left H hx.le
    apply (at_stationary hx hs.le h).trans
    unfold score
    have e : x*(cos (arcsin (sin u/x))-1+sin u/x*arcsin (sin u/x)) =
        x*(cos (arcsin (sin u/x))-1)+sin u*arcsin (sin u/x) := by
      field_simp
    have e' : x*((sin u/x)^2*(1/2+(sin u/x)^2/14)) =
        (sin u)^2/(2*x)+(sin u)^4/(14*x^3) := by field_simp
    rw [e,e'] at H'
    rw [show (1-x)^2*(sin u)^2/(2*x) = (sin u)^2/(2*x)-(1-x/2)*(sin u)^2 by
      field_simp; ring]
    linarith only [H',hc]
  · apply (at_endpoint hx (le_of_not_ge h)).trans
    rw [score,cos_pi_div_two]
    linarith only [hc,mul_le_mul_of_nonneg_right (by linarith [pi_lt_d6] : π/2 ≤ 11/7) hs.le]

end ShortChords
end

/-! ## Mesh -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- Mesh points and the polynomial majorant for the sine. -/
def mesh (i : ℕ) : ℝ := ((i:ℝ)/320)^2
def polyS (y : ℝ) : ℝ := (11*y-y^3)/14
def level (j i : ℕ) := profileR j (polyS (mesh i))
def delta (j i : ℕ) := level j (i+1) - level j i
def cover (k i : ℕ) (y : ℝ) : ℝ :=
  if k=0 ∧ i=0 then y / mesh 1 else if mesh i < y then 1 else 0

theorem mesh_mono : Monotone mesh := by
  intro i j h
  unfold mesh
  gcongr

theorem mesh_nonneg (i : ℕ) : 0 ≤ mesh i := sq_nonneg _
theorem mesh_pos {i : ℕ} (h : 0 < i) : 0 < mesh i := by unfold mesh; positivity
theorem mesh_top : mesh 320 = 1 := by norm_num [mesh]
theorem mesh_zero : mesh 0 = 0 := by norm_num [mesh]

theorem mesh_locate {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    ∃ k : ℕ, k < 320 ∧ mesh k < y ∧ y ≤ mesh (k+1) := by
  have he : ∃ i, y ≤ mesh i := ⟨320, by rwa [mesh_top]⟩
  let m := Nat.find he
  have hu : y ≤ mesh m := Nat.find_spec he
  have hl : m ≤ 320 := Nat.find_min' he (by rwa [mesh_top])
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,mesh_zero] at hu; linarith)
  refine ⟨m-1,by omega,?_,by rwa [Nat.sub_add_cancel hm]⟩
  exact lt_of_not_ge (Nat.find_min he (show m-1 < m by omega))

theorem polyS_mono {y z : ℝ} (hy : 0 ≤ y) (h : y ≤ z) (hz : z ≤ 1) :
    polyS y ≤ polyS z := by
  have hm : y^2+y*z+z^2 ≤ 11 := by nlinarith
  unfold polyS
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hm)]

theorem polyS_bounds {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    0 ≤ polyS y ∧ polyS y ≤ 5/7 := by
  have h := polyS_mono le_rfl hy hy'
  have g := polyS_mono hy hy' le_rfl
  norm_num [polyS] at h g ⊢
  constructor <;> linarith

theorem sine_upper {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 4/5) :
    sin x ≤ x - 3/20*x^3 := by
  let f y := y - 3/20*y^3 - sin y
  have H : f 0 ≤ f x := by
    refine rises hx ?_ ?_
    · unfold f
      fun_prop
    intro y hy hy'
    have h : 12/25*y ≤ sin (y/2) := by
      have h₀ : (y/2)^2 ≤ 4/25 := by nlinarith
      linarith only [sine_lower (by linarith : 0 ≤ y/2),mul_le_mul_of_nonneg_right h₀ hy.le,hy]
    refine ⟨1-9/20*y^2-cos y,?_,?_⟩
    · convert ((hasDerivAt_id' y).sub (((hasDerivAt_id' y).pow 3).const_mul
        (3/20))).sub (hasDerivAt_sin y) using 1
      norm_num
      ring
    · have he : cos y = 1 - 2*(sin (y/2))^2 := by
        have H := cos_two_mul' (y/2)
        rw [show 2*(y/2) = y by ring] at H
        linarith [sin_sq_add_cos_sq (y/2)]
      nlinarith [pow_le_pow_left₀ (by positivity) h 2]
  simpa [f] using H

theorem sine_poly {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    sin (π/4*y) ≤ polyS y := by
  have hp := pi_pos
  have H : π/4*y ≤ 4/5 := by nlinarith [pi_lt_d6]
  apply (sine_upper (by positivity) H).trans
  have h₁ : 3/20*(π/4)^3 ≥ 1/14 := by
    have h₂ : (785:ℝ)/1000 ≤ π/4 := by linarith [pi_gt_d6]
    linarith only [pow_le_pow_left₀ (by norm_num) h₂ 3]
  unfold polyS
  linarith only [mul_le_mul_of_nonneg_right (by linarith [pi_lt_d6] : π/4 ≤ 11/14) hy,
    mul_le_mul_of_nonneg_right h₁ (pow_nonneg hy 3)]

theorem small_mono {x u v : ℝ} (hx : 0 < x) (hx' : x ≤ 5/7)
    (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 5/7) : small x u ≤ small x v := by
  let f z := (1-x)^2*z^2/(2*x)+z^4/(14*x^3)
  let g z := 11*z/7-x-(1-x/2)*z^2
  have join : f x = g x := by unfold f g; field_simp; ring
  have mono₁ {y z : ℝ} (hy : 0 ≤ y) (hz : y ≤ z) : f y ≤ f z := by
    unfold f
    gcongr
  have mono₂ {y z : ℝ} (hy : 0 ≤ y) (hz : y ≤ z) (hz' : z ≤ 5/7) : g y ≤ g z := by
    have h₀ : (1-x/2)*(y+z) ≤ 11/7 := by nlinarith
    unfold g
    linarith only [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr h₀)]
  unfold small
  split_ifs with h₁ h₂ h₃
  · exact mono₁ hu h
  · exact (mono₁ hu h₁).trans (join.trans_le (mono₂ hx.le (le_of_not_ge h₂) hv))
  · linarith
  · exact mono₂ hu h hv

theorem profile_mono {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 20)
    {u v : ℝ} (hu : 0 ≤ u) (h : u ≤ v) (hv : v ≤ 5/7) :
    profileR j u ≤ profileR j v := by
  unfold profileR
  split_ifs with he
  · unfold star
    gcongr
  obtain ⟨hx,hx'⟩ := node_bounds (by omega : 2 ≤ j) hj'
  exact small_mono hx hx' hu h hv

theorem level_zero (j : ℕ) : level j 0 = 0 := by
  have hn : 0 ≤ node j := by unfold node; split <;> positivity
  simp [level,mesh_zero,polyS,profileR,star,small,hn]

theorem delta_nonneg {j i : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 20) (hi : i < 320) :
    0 ≤ delta j i := by
  have h : mesh (i+1) ≤ 1 := (mesh_mono hi).trans_eq mesh_top
  have h' := mesh_mono (Nat.le_succ i)
  apply sub_nonneg.mpr
  exact profile_mono hj hj' (polyS_bounds (mesh_nonneg i) (h'.trans h)).1
    (polyS_mono (mesh_nonneg i) h' h) (polyS_bounds (mesh_nonneg _) h).2

theorem scale_profile {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 20)
    {r z : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ 1/144) :
    profileR j (r*z) ≤ r * profileR j z := by
  have H (d : ℕ) (hd : 1 ≤ d) : (r*z)^d ≤ r*z^d := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hr hr' (by omega)) (by positivity)
  unfold profileR
  split_ifs with he
  · unfold star
    linarith only [H 2 (by decide),H 4 (by decide)]
  have hn : 1/144 ≤ node j := by
    rw [node, if_neg (by omega : j≠21)]
    have h : (2:ℝ) ≤ j := by exact_mod_cast (show 2≤j by omega)
    nlinarith
  have hp := hz'.trans hn
  have hq := (mul_le_of_le_one_left hz hr').trans hp
  have hx : 0 < node j := by linarith
  rw [small,small,if_pos hq,if_pos hp,mul_add,mul_div_assoc',mul_div_assoc']
  rw [show r*((1-node j)^2*z^2) = (1-node j)^2*(r*z^2) by ring]
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (H 2 (by decide)) (sq_nonneg _)) (by positivity))
      (div_le_div_of_nonneg_right (H 4 (by decide)) (by positivity))

theorem first_cell {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 20)
    {y : ℝ} (hy : 0 < y) (hy' : y ≤ mesh 1) :
    profileR j (sin (π/4*y)) ≤ y / mesh 1 * level j 1 := by
  have hm := mesh_pos (by decide : 0 < 1)
  have hu : mesh 1 ≤ 1 := by norm_num [mesh]
  have hr := div_pos hy hm
  have hr' := (div_le_one hm).mpr hy'
  have hz : polyS (mesh 1) ≤ 1/144 := by norm_num [polyS,mesh]
  have hz₀ : 0 ≤ polyS (mesh 1) := by norm_num [polyS,mesh]
  have hπ := pi_pos
  refine le_trans ?_ (scale_profile hj hj' hr.le hr' hz₀ hz)
  have H : π/4*y ≤ y / mesh 1 * polyS (mesh 1) := by
    have h : π/4 ≤ (11 - mesh 1 ^ 2)/14 := by
      norm_num [mesh]
      linarith [pi_lt_d6]
    refine (mul_le_mul_of_nonneg_right h hy.le).trans_eq ?_
    unfold polyS
    field_simp
  exact profile_mono hj hj' (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
    ((sin_le (by positivity)).trans H)
    ((mul_le_of_le_one_left hz₀ hr').trans (by linarith))

theorem cover_nonneg {y : ℝ} (hy : 0 ≤ y) (k i : ℕ) : 0 ≤ cover k i y := by
  have := mesh_pos (by decide : 0<1)
  unfold cover
  split_ifs <;> positivity

theorem cover_profile {j : ℕ} (hj : 1 ≤ j) (hj' : j ≤ 20)
    (k : ℕ) {y : ℝ} (hy : 0 < y) (hy' : y ≤ 1) :
    profileR j (sin (π/4*y)) ≤ ∑ i ∈ range 320, cover k i y * delta j i := by
  obtain ⟨m,hm,h₁,h₂⟩ := mesh_locate hy hy'
  have h₃ : mesh (m+1) ≤ 1 := (mesh_mono hm).trans_eq mesh_top
  refine le_trans (b:=∑ i ∈ range (m+1), cover k i y * delta j i) ?_
    (sum_le_sum_of_subset_of_nonneg (range_mono hm) (fun i hi _ =>
      mul_nonneg (cover_nonneg hy.le _ _) (delta_nonneg hj hj' (mem_range.mp hi))))
  by_cases e : k=0 ∧ y ≤ mesh 1
  · have hm₀ : m=0 := by
      by_contra h
      exact (not_lt.mpr ((e.2).trans (mesh_mono (by omega : 1≤m)))) h₁
    rw [hm₀,e.1]
    simpa [cover,delta,level_zero] using first_cell hj hj' hy e.2
  have H : profileR j (sin (π/4*y)) ≤ level j (m+1) := by
    have hp := pi_pos
    exact profile_mono hj hj' (sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith))
      ((sine_poly hy.le hy').trans (polyS_mono hy.le h₂ h₃))
      (polyS_bounds (mesh_nonneg _) h₃).2
  apply H.trans
  have he : level j (m+1) = ∑ i ∈ range (m+1), delta j i := by
    unfold delta
    rw [sum_range_sub,level_zero,sub_zero]
  rw [he]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  apply le_mul_of_one_le_left (delta_nonneg hj hj' (by omega))
  unfold cover
  split_ifs with h h'
  · exact (one_le_div (mesh_pos (by decide : 0 < 1))).mpr (le_of_not_ge (fun hu => e ⟨h.1,hu⟩))
  · exact le_rfl
  · exact False.elim (h' ((mesh_mono (by omega : i ≤ m)).trans_lt h₁))

theorem cast_y (i : ℕ) : (Grid.y i : ℝ) = mesh i := by
  unfold Grid.y mesh
  push_cast
  rfl

theorem cast_profile {j : ℕ} (hj' : j ≤ 20) (i : ℕ) :
    (Grid.profile j (Grid.s i) : ℝ) = level j i := by
  have he : (Grid.s i : ℝ) = polyS (mesh i) := by
    unfold Grid.s polyS
    push_cast
    rw [cast_y]
  have hx : (Grid.x j : ℝ) = node j := by
    rw [node,if_neg (by omega : j≠21)]
    unfold Grid.x
    push_cast
    rfl
  unfold level profileR Grid.profile
  dsimp only
  rw [← he,← hx]
  split_ifs with h
  · unfold star
    push_cast
    rfl
  all_goals
    unfold small
    simp only [Rat.cast_le]
    split_ifs
    first | contradiction | (push_cast; rfl)

theorem cast_lhs {j : ℕ} (hj' : j ≤ 20) (k l : ℕ) :
    (Grid.lhs k l j : ℝ) =
      ∑ i ∈ range 320, (Grid.envelope k l i : ℝ) * delta j i := by
  rw [Grid.lhs,rat_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Grid.increment,Rat.cast_mul,Rat.cast_sub,cast_profile hj',cast_profile hj',delta]

end ShortChords
end

/-! ## Envelope -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- Lower approximation for the scaled tail index. -/
def cut (l : ℕ) (y R : ℝ) : ℝ :=
  l + (if l < 8 then (⌊(l:ℝ)*y/R⌋ : ℝ) else l*y/R-1)
def roof (l : ℕ) (y r R : ℝ) : ℝ :=
  let P := cut l y R
  if P+1 ≤ l/r then 2*l*(171/100*l/r-P-1)/(P*(P+1)) else 0

theorem cast_env_zero (l i : ℕ) : (Grid.envelope 0 l i : ℝ) =
    2*(171/100)*mesh 1/(max (mesh i) (mesh 1))^2 := by
  unfold Grid.envelope
  dsimp only
  rw [if_pos rfl]
  push_cast
  rw [cast_y,cast_y]

theorem cast_env {k : ℕ} (hk : k ≠ 0) (l i : ℕ) : (Grid.envelope k l i : ℝ) =
    roof l (mesh i) (mesh k) (mesh (k+1)) := by
  let u := (l:ℚ)*Grid.y i/Grid.y (k+1)
  let P : ℚ := l + (if l < 8 then (u.floor : ℚ) else u-1)
  have he : (P:ℝ) = cut l (mesh i) (mesh (k+1)) := by
    have hu : (u:ℝ) = l*mesh i/mesh (k+1) := by
      unfold u
      push_cast
      rw [cast_y,cast_y]
    unfold P cut
    rw [← hu,Rat.floor_cast]
    split_ifs <;> push_cast <;> rfl
  unfold Grid.envelope
  dsimp only
  rw [if_neg hk]
  change ((if P+1 ≤ l/Grid.y k then 2*(l:ℚ)*(171/100*l/Grid.y k-P-1)/(P*(P+1))
    else 0 : ℚ) : ℝ) = _
  unfold roof
  dsimp only
  have H : P+1 ≤ l/Grid.y k ↔ cut l (mesh i) (mesh (k+1))+1 ≤ l/mesh k := by
    rw [← Rat.cast_le (K:=ℝ)]
    push_cast
    rw [he,cast_y]
  split_ifs with h h' <;> first | tauto | (push_cast; rw [he,cast_y]) | simp

theorem cut_pos {l : ℕ} {y R : ℝ} (hl : 1 ≤ l) (hy : 0 ≤ y) (hR : 0 < R) :
    0 < cut l y R := by
  have h : (0:ℝ) < l := by exact_mod_cast (show 0<l by omega)
  unfold cut
  split_ifs with he
  · have hf : 0 ≤ ⌊(l:ℝ)*y/R⌋ := Int.floor_nonneg.mpr (by positivity)
    positivity
  have hh : (8:ℝ) ≤ l := by exact_mod_cast (show 8≤l by omega)
  linarith [show 0 ≤ (l:ℝ)*y/R by positivity]

theorem roof_nonneg {l : ℕ} {y r R : ℝ} (hl : 1 ≤ l) (hy : 0 ≤ y)
    (hr : 0 < r) (hR : 0 < R) : 0 ≤ roof l y r R := by
  have hP := cut_pos hl hy hR
  unfold roof
  dsimp only
  split_ifs with he
  · have h : (l:ℝ)/r ≤ 171/100*l/r :=
      div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) l]) hr.le
    have H : 0 ≤ 171/100*l/r-cut l y R-1 := by linarith
    positivity
  exact le_rfl

theorem cut_lower {N y R : ℝ} {a : ℕ} (ha : 1 ≤ a) (hy : 0 ≤ y)
    (hR : 0 < R) (har : (a:ℝ) ≤ N*R) :
    let l := min a 8
    let P := cut l y R
    let p := a+⌊N*y⌋₊
    a*P ≤ l*(p:ℝ) ∧ a*(P+1) ≤ l*((p:ℝ)+1) := by
  have hN : 0 ≤ N := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg a).trans har) hR
  have hd : (a:ℝ)*y/R ≤ N*y := by
    rw [div_le_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_right har hy]
  dsimp only
  by_cases e : a < 8
  · rw [min_eq_left e.le,cut,if_pos e,Nat.cast_add,
      ← Int.natCast_floor_eq_floor (by positivity : 0 ≤ (a:ℝ)*y/R),Int.cast_natCast]
    have hh : (⌊(a:ℝ)*y/R⌋₊:ℝ) ≤ ⌊N*y⌋₊ := by exact_mod_cast Nat.floor_mono hd
    constructor <;> gcongr
  · have he : (8:ℝ) ≤ a := by exact_mod_cast (show 8≤a by omega)
    rw [min_eq_right (by omega : 8≤a),cut,if_neg (by decide : ¬8<8),Nat.cast_add]
    norm_num
    have H := hd.trans (Nat.lt_floor_add_one (N*y)).le
    have hh : (a:ℝ)*(8*y/R) = 8*((a:ℝ)*y/R) := by ring
    constructor <;> linarith only [hh,H,he]

theorem scale_roof {N p a l P r : ℝ} (ha : 0 < a) (hl : 0 < l)
    (hp : 0 < p) (hP : 0 < P) (hr : 0 < r)
    (hN : N*r ≤ a) (hpN : p+1 ≤ N)
    (h₁ : a*P ≤ l*p) (h₂ : a*(P+1) ≤ l*(p+1)) :
    P+1 ≤ l/r ∧ 2*a*(171/100*N-p-1)/(p*(p+1)) ≤
      2*l*(171/100*l/r-P-1)/(P*(P+1)) := by
  have hn := (le_div_iff₀ hr).mpr hN
  have h₃ : l*N ≤ a*(l/r) := by
    refine (mul_le_mul_of_nonneg_left hn hl.le).trans_eq ?_
    ring
  have h₄ := mul_le_mul_of_nonneg_left hpN hl.le
  have h₅ : P+1 ≤ l/r := le_of_mul_le_mul_left (h₂.trans (h₄.trans h₃)) ha
  refine ⟨h₅,?_⟩
  let X := 171/100*N-p-1
  rw [show 171/100*l/r = 171/100*(l/r) by ring]
  let Y := 171/100*(l/r)-P-1
  have h₆ : l*X ≤ a*Y := by
    unfold X Y
    linarith only [h₃,h₂]
  have h₇ : 0 ≤ Y := by
    unfold Y
    linarith only [h₅,div_pos hl hr]
  change 2*a*X/(p*(p+1)) ≤ 2*l*Y/(P*(P+1))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_of_mul_le_mul_left _ (mul_pos ha hl)
  have he := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h₆ (show 0 ≤ a*a*P*(P+1) by positivity),
    mul_le_mul_of_nonneg_right he (show 0 ≤ a*Y by positivity)]

theorem rest_tail {a q : ℕ} {N y : ℝ} (L : ℕ → ℝ)
    (hN : 0 < N) (hy : 0 ≤ y) :
    (∑ k ∈ Ico (a+1) (q+1), L k * (if y < ((k-a:ℕ):ℝ)/N then 1 else 0)) =
    ∑ k ∈ Ico (a+⌊N*y⌋₊+1) (q+1), L k := by
  have he : (Ico (a+1) (q+1)).filter (fun k => y < ((k-a:ℕ):ℝ)/N) =
      Ico (a+⌊N*y⌋₊+1) (q+1) := by
    ext k
    simp only [mem_filter,mem_Ico,lt_div_iff₀ hN,mul_comm y N,
      ← Nat.floor_lt (by positivity : 0 ≤ N*y)]
    omega
  rw [← he,sum_filter]
  exact sum_congr rfl fun k _ => by split_ifs <;> simp

theorem upper_rest {a q : ℕ} {N y r R : ℝ} {L : ℕ → ℝ}
    (hqN : (q:ℝ) ≤ N) (ha : 1 ≤ a) (hb : TailBound N q a L)
    (hy : 0 ≤ y) (hr : 0 < r) (hR : 0 < R)
    (har : N*r ≤ a) (haR : (a:ℝ) ≤ N*R) :
    ∑ k ∈ Ico (a+⌊N*y⌋₊+1) (q+1), L k ≤ roof (min a 8) y r R := by
  let p := a+⌊N*y⌋₊
  let l := min a 8
  have hl : 1 ≤ l := by unfold l; omega
  by_cases e : p < q
  · have hpa : a ≤ p := Nat.le_add_right _ _
    have hp : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
    have hl₀ : (0:ℝ) < l := by exact_mod_cast (show 0<l by omega)
    have ha₀ : (0:ℝ) < a := by exact_mod_cast (show 0<a by omega)
    have hpN : (p:ℝ)+1 ≤ N := by
      refine le_trans ?_ hqN
      exact_mod_cast (show p+1≤q by omega)
    obtain ⟨h₁,h₂⟩ := cut_lower ha hy hR haR
    obtain ⟨h₃,h₄⟩ := scale_roof ha₀ hl₀ hp (cut_pos hl hy hR) hr har hpN h₁ h₂
    apply (hb p hpa e).trans
    unfold roof
    dsimp only
    rw [if_pos h₃]
    exact h₄
  · rw [Ico_eq_empty_of_le (by unfold p at e; omega : q+1 ≤ a+⌊N*y⌋₊+1),sum_empty]
    exact roof_nonneg hl hy hr hR

theorem near_zero {a q : ℕ} {N y R : ℝ} {L : ℕ → ℝ}
    (hN : 0 < N) (ha : 1 ≤ a) (hb : TailBound N q a L)
    (hy : 0 < y) (hR : 0 < R) (haR : (a:ℝ) ≤ N*R) :
    ∑ k ∈ Ico (a+⌊N*y⌋₊+1) (q+1), L k ≤ 2*(171/100)*R/y^2 := by
  let p := a+⌊N*y⌋₊
  by_cases e : p < q
  · have hpa : a ≤ p := Nat.le_add_right _ _
    have hp : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
    have ha₁ : (1:ℝ) ≤ a := by exact_mod_cast ha
    have hu : N*y ≤ p := by
      unfold p
      rw [Nat.cast_add]
      linarith [Nat.lt_floor_add_one (N*y)]
    apply (hb p hpa e).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have H := pow_le_pow_left₀ (by positivity) hu 2
    linarith only [mul_le_mul_of_nonneg_right H hR.le,
      mul_le_mul_of_nonneg_right haR (show 0 ≤ N*y^2 by positivity),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (show 0 ≤ ((p:ℝ)+1)*y^2 by positivity),
      mul_pos hR hp]
  · rw [Ico_eq_empty_of_le (by unfold p at e; omega : q+1 ≤ a+⌊N*y⌋₊+1),sum_empty]
    positivity

theorem cover_bound {a q k : ℕ} {N : ℝ} {L : ℕ → ℝ}
    (hN : 0 < N) (hqN : (q:ℝ) ≤ N) (ha : 1 ≤ a) (haq : a < q)
    (hb : TailBound N q a L) (har : N*mesh k ≤ a) (haR : (a:ℝ) ≤ N*mesh (k+1))
    (i : ℕ) :
    ∑ r ∈ Ico (a+1) (q+1), L r * cover k i (((r-a:ℕ):ℝ)/N) ≤
      (Grid.envelope k (min a 8) i : ℝ) := by
  have hm := mesh_pos (by decide : 0<1)
  have he (h : ¬(k=0 ∧ i=0)) :
      (∑ r ∈ Ico (a+1) (q+1), L r * cover k i (((r-a:ℕ):ℝ)/N)) =
      ∑ r ∈ Ico (a+⌊N*mesh i⌋₊+1) (q+1), L r := by
    simp only [cover,if_neg h]
    exact rest_tail L hN (mesh_nonneg i)
  by_cases hk : k=0
  · rw [hk,cast_env_zero]
    by_cases hi : i=0
    · rw [hi,mesh_zero,max_eq_right hm.le]
      simp only [cover, and_self, if_true, mul_div_assoc',← sum_div]
      rw [div_le_div_iff₀ hm (by positivity)]
      have H := (div_le_iff₀ hN).mpr (first_moment hN ha haq hb)
      linarith only [mul_le_mul_of_nonneg_right H (sq_nonneg (mesh 1))]
    · have ee := he (by omega)
      rw [hk] at ee
      rw [ee,max_eq_left (mesh_mono (by omega : 1 ≤ i))]
      rw [hk] at haR
      exact near_zero hN ha hb (mesh_pos (by omega)) hm haR
  · rw [he (by omega),cast_env hk]
    exact upper_rest hqN ha hb (mesh_nonneg _) (mesh_pos (by omega)) (mesh_pos (by omega)) har haR

end ShortChords
end

/-! ## Transfer -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- Cover a mass by successive mesh increments and then sum first by mesh
intervals. The exceptional coefficient in the first interval is controlled
by the first moment in `cover_bound`. -/
theorem grid_transfer : GridTransfer := by
  intro N q a L hN hqN ha haq hL hb
  have ha₀ : (0:ℝ) < a := by exact_mod_cast (show 0<a by omega)
  have haN : (a:ℝ) ≤ N := (show (a:ℝ) ≤ q by exact_mod_cast haq.le).trans hqN
  obtain ⟨k,hk,h₁,h₂⟩ := mesh_locate (div_pos ha₀ hN) ((div_le_one hN).mpr haN)
  have har : N*mesh k ≤ a := by rw [mul_comm]; exact ((lt_div_iff₀ hN).mp h₁).le
  have haR : (a:ℝ) ≤ N*mesh (k+1) := by rw [mul_comm]; exact (div_le_iff₀ hN).mp h₂
  refine ⟨k,hk,?_,?_⟩
  · have hm := mesh_nonneg (k+1)
    unfold Grid.tau
    push_cast
    rw [cast_y,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [haR]
  intro j hj hj'
  rw [cast_lhs hj']
  let Y (r : ℕ) := ((r-a:ℕ):ℝ)/N
  calc
    _ ≤ ∑ r ∈ Ico (a+1) (q+1), ∑ i ∈ range 320,
          L r * cover k i (Y r) * delta j i := by
      refine sum_le_sum fun r hr => ?_
      obtain ⟨hl,hu⟩ := mem_Ico.mp hr
      have hp : (0:ℝ) < (r-a:ℕ) := by exact_mod_cast (show 0<r-a by omega)
      have hY : Y r ≤ 1 := (div_le_one hN).mpr
        ((show ((r-a:ℕ):ℝ) ≤ q by exact_mod_cast (show r-a≤q by omega)).trans hqN)
      have he : sn N (r-a) = sin (π/4*Y r) := by unfold sn step Y; congr 1; ring
      rw [he]
      apply (mul_le_mul_of_nonneg_left (cover_profile hj hj' k (div_pos hp hN) hY)
        (hL r hl (by omega))).trans_eq
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun i hi => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (cover_bound hN hqN ha haq hb har haR i)
        (delta_nonneg hj hj' (mem_range.mp hi))

/-- The entire analytic estimate, conditional only on the Boolean calculation. -/
theorem scalar_of_grid (cert : Grid.check = true) : OneChord :=
  scalar_of_tests star_bound small_bound grid_transfer cert

/-- All mathematical arguments are independent of the method used to prove
the exact numerical certificate. -/
theorem both_of_grid (cert : Grid.check = true) : FullOdd ∧ FullComparison :=
  both_of_scalar (scalar_of_grid cert)

end ShortChords
end

/-! ## GridRun -/

namespace ShortChords.Grid
set_option maxHeartbeats 0 in
theorem evaluated : check = true := by native_decide

theorem finite_margin (k l j : Nat)
    (hk : k < 320) (hl : 1 ≤ l) (hl' : l ≤ 8) (hj : 1 ≤ j) (hj' : j ≤ 20) :
    lhs k l j + 9/10000 < rhs k j :=
  sound evaluated k l j hk hl hl' hj hj'

#print axioms sound
#print axioms finite_margin
end ShortChords.Grid

/-! ## Theorems -/

noncomputable section
namespace ShortChords
open Finset Real
variable {n : ℕ} {z : Fin n → ℂ}

/-- Both paper statements with the rational calculation discharged. -/
theorem both : FullOdd ∧ FullComparison := both_of_grid Grid.evaluated

theorem odd_case : FullOdd := both.left

theorem fixed_perimeter : FullComparison := both.right

/-- The discriminant in the notation of the paper. -/
def deltaProduct (z : Fin n → ℂ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ univ.filter (fun j => i < j), ‖z i - z j‖^2

theorem deltaProduct_eq (z : Fin n → ℂ) : deltaProduct z = discriminant z := by
  let f (i j : Fin n) : ℝ := if i < j then ‖z i-z j‖ else 1
  have E : deltaProduct z = (∏ i, ∏ j, f i j)^2 := by
    unfold deltaProduct f
    simp_rw [← prod_filter,← prod_pow]
  rw [E,sq]
  conv_lhs => rhs; rw [prod_comm]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have h : univ.erase i = univ.filter (fun j => j ≠ i) := by
    ext j
    simp
  rw [h,prod_filter,← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with ht|ht|ht
  · simp [f,ht,ht.not_gt,ht.ne']
  · simp [f,ht]
  · simp [f,ht,ht.not_gt,ht.ne,norm_sub_rev (z i)]

/-- Erdős problem 1045 in odd order, using each unordered pair once. -/
theorem erdos1045 (n : ℕ) (z : Fin n → ℂ)
    (hn : 3 ≤ n) (ho : Odd n) (hd : ∀ i j, ‖z i-z j‖ ≤ 2) :
    let M := (n:ℝ)^n / (cos (π/(2*(n:ℝ))))^(n*(n-1))
    deltaProduct z ≤ M ∧ (deltaProduct z = M ↔ RegularOdd z) := by
  rw [deltaProduct_eq]
  exact odd_case n z hn ho hd

/-- The displayed upper bound is attained. -/
theorem erdos1045_sharp (n : ℕ) (hn : 3 ≤ n) (ho : Odd n) :
    ∃ z : Fin n → ℂ, DiameterTwo z ∧ RegularOdd z ∧
      deltaProduct z = (n:ℝ)^n / (cos (π/(2*(n:ℝ))))^(n*(n-1)) := by
  obtain ⟨z,hd,he⟩ := sharp_example hn ho
  exact ⟨z,hd,(odd_case n z hn ho hd).2.mp he,(deltaProduct_eq z).trans he⟩

end ShortChords
end

-- Final type and axiom checks.
#check ShortChords.erdos1045
#check ShortChords.erdos1045_sharp
#check ShortChords.fixed_perimeter
#print axioms ShortChords.both_of_grid
#print axioms ShortChords.erdos1045
#print axioms ShortChords.fixed_perimeter
