import Channel.LoadBound
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The two-sided order of closed-face congestion in unit balls. -/
namespace Channel.Skeleton
open Presentation.Mesh
open scoped Classical
noncomputable section

variable {n h k r m M : ℕ} {R : ℝ}

def loss (r h k : ℕ) :=
  max (lowerLoss r h k) (auxConst k (r-k) h * 8^r)

lemma loss_one (r h k : ℕ) : 1 ≤ loss r h k :=
  ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)

def FullMap (n r h k : ℕ) (R : ℝ) (M : ℕ) (pR : 0 < R) : Prop :=
  ∃ f : Vec r → Vec k, LipschitzOnWith ⟨R/n,by positivity⟩ f (side n r) ∧
    Set.MapsTo f (side n r) (side R k) ∧ Load n h f M

lemma FullMap.possible {pR : 0 < R} (a : FullMap n r h k R M pR) :
    Possible n r h k R M := by
  obtain ⟨f,c,v,u⟩ := a
  exact ⟨f,c.continuousOn.mono (skeleton_side n r h),fun _ h => v (skeleton_side _ _ _ h),u⟩

theorem upper (pn : 0 < n) (pR : 0 < R) (hk : h < k) (kr : k ≤ r) :
    ∃ M, FullMap n r h k R M pR ∧ (M:ℝ) ≤ loss r h k * target n r h k R := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le kr
  obtain ⟨M,C,v,b⟩ := safe_code pn pR hk m
  refine ⟨_,⟨_,geo_lip pn pR C,geo_range pn pR C,geo_load pn pR v⟩,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,loss,add_tsub_cancel_left]
  refine (mul_le_mul_of_nonneg_right b (by positivity : 0 ≤ (8:ℝ)^(k+m))).trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (target_pos _ _ _ _ _).le

theorem theorem_nine (pn : 0 < n) (pR : 1 ≤ R) (hk : h < k) (kr : k ≤ r) :
    Possible n r h k R (congestion n r h k R) ∧
    target n r h k R ≤ loss r h k * congestion n r h k R ∧
    (congestion n r h k R : ℝ) ≤ loss r h k * target n r h k R ∧
    ∃ M, FullMap n r h k R M (zero_lt_one.trans_le pR) ∧
      (M:ℝ) ≤ loss r h k * target n r h k R := by
  obtain ⟨M,u,b⟩ := upper pn (zero_lt_one.trans_le pR) hk kr
  have v := u.possible
  have s : {M | Possible n r h k R M}.Nonempty := ⟨M,v⟩
  have e : Possible n r h k R (congestion n r h k R) := Nat.sInf_mem s
  have g : congestion n r h k R ≤ M := Nat.sInf_le v
  exact ⟨e,(lower pn pR (hk.le.trans kr) hk.le e).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
    (Nat.cast_le.mpr g).trans b,M,u,b⟩

def threshold (n r h k : ℕ) := (n:ℝ)^(((r-h:ℕ):ℝ)/(k-h:ℕ))

lemma threshold_exact (pn : 0 < n) (hk : h < k) (r : ℕ) :
    threshold n r h k ^ (k-h) = (n:ℝ)^(r-h) := by
  rw [threshold,← Real.rpow_mul_natCast (by positivity),
    div_mul_cancel₀ _ (by have := Nat.sub_pos_of_lt hk; positivity),Real.rpow_natCast]

lemma threshold_le (pn : 0 < n) (hk : h < k) (kr : k ≤ r) :
    (n:ℝ) ≤ threshold n r h k := by
  have p : (1:ℝ) ≤ n := by exact_mod_cast pn
  have u := Nat.sub_pos_of_lt hk
  rw [threshold]
  exact Real.self_le_rpow_of_one_le p ((one_le_div (by positivity)).mpr
    (by exact_mod_cast Nat.sub_le_sub_right kr h))

theorem sufficient_side (pn : 0 < n) (hk : h < k) (kr : k ≤ r)
    (u : threshold n r h k ≤ R) : (congestion n r h k R : ℝ) ≤ loss r h k := by
  have g : (n:ℝ) ≤ R := (threshold_le pn hk kr).trans u
  have pR := (show (1:ℝ) ≤ n by exact_mod_cast pn).trans g
  have v := (theorem_nine pn pR hk kr).2.2.1
  have pos := zero_lt_one.trans_le pR
  have w : (n:ℝ)^(r-h) ≤ R^(k-h) := (threshold_exact pn hk r).symm.le.trans
    (pow_le_pow_left₀ ((by positivity : (0:ℝ) ≤ n).trans (threshold_le pn hk kr)) u _)
  have e : (n:ℝ)^r ≤ R^k := by
    have d := mul_le_mul w (pow_le_pow_left₀ (by positivity) g h) (by positivity) (by positivity)
    rwa [← pow_add,← pow_add,Nat.sub_add_cancel (hk.le.trans kr),Nat.sub_add_cancel hk.le] at d
  have t : target n r h k R ≤ 1 :=
    max_le (max_le le_rfl ((div_le_one (by positivity)).mpr e)) ((div_le_one (by positivity)).mpr w)
  exact v.trans (mul_le_of_le_one_right (zero_le_one.trans (loss_one r h k)) t)

theorem necessary_side (pn : 0 < n) (pR : 1 ≤ R) (hk : h < k) (kr : k ≤ r)
    (u : Possible n r h k R M) :
    threshold n r h k ^ (k-h) ≤ lowerLoss r h k * M * R^(k-h) := by
  have pos := zero_lt_one.trans_le pR
  rw [threshold_exact pn hk]
  exact (div_le_iff₀ (by positivity)).mp
    ((le_max_right _ _).trans (lower pn pR (hk.le.trans kr) hk.le u))

end
end Channel.Skeleton

