import Proof.CubeSums

/-! Simultaneous parameter bounds for all subset sizes. -/
namespace BD.Cube
open Real Finset
noncomputable section

variable {k d l t L : ℕ}

structure Shape (k d l : ℕ) : Prop where
  outer : 0 < k
  inner : 0 < d
  depth : 2 ≤ l
  count : (min d k+k)*d+1 ≤ 2^l
  scale : 4*(l+Sieve.searchBits l+1) ≤ k

def window (l : ℕ) := 2^(Sieve.searchBits l)

def gain (d l : ℕ) (S : Sets k) : ℝ :=
  if k ≤ 4*S.card then ((capacity S-window l:ℕ):ℝ)^d * signBound d else 1

lemma Shape.card (h : Shape k d l) : d+k+1 ≤ 2^l := by
  apply le_trans _ h.count
  have small : 1 ≤ min d k := le_min h.inner h.outer
  have cmp := Nat.mul_le_mul_right d (Nat.add_le_add_right small k)
  rw [add_mul,one_mul] at cmp
  have := Nat.le_mul_of_pos_right k h.inner
  omega

lemma Shape.space_at {R : ℕ} (pos : 0 < R) (rc : R+1 ≤ 2^l) (h : Shape k d l) {S : Sets k} (a : k ≤ 4*S.card) :
    d+1 ≤ capacity S ∧ capacity S ≤ 2^k ∧ (R+1)*window l ≤ capacity S ∧
      window l < capacity S := by
  have large := h.scale
  have c := h.card
  have t : S.card ≤ k := by simpa using card_le_univ S
  have room : (R+1)*window l ≤ capacity S := by
    apply (Nat.mul_le_mul_right _ rc).trans
    unfold window capacity
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨le_trans (show d+1 ≤ 2^l by omega) ?_,?_,room,?_⟩
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  have := Nat.mul_pos pos (show 0 < window l by unfold window; positivity)
  rw [add_mul,one_mul] at room
  omega

lemma Shape.space (h : Shape k d l) {S : Sets k} (a : k ≤ 4*S.card) :
    d+1 ≤ capacity S ∧ capacity S ≤ 2^k ∧ (k+1)*window l ≤ capacity S ∧
      window l < capacity S := by
  exact h.space_at h.outer (by have := h.card; omega) a

lemma Shape.positive (h : Shape k d l) (S : Sets k) : 0 < gain d l S := by
  unfold gain
  split
  next a =>
    exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt (h.space a).2.2.2)) _)
      (signBound_pos h.inner)
  exact zero_lt_one

theorem Shape.layers (h : Shape k d l) (o : HadamardOrder d) (z : ℕ) :
    Layers (Core.port d z) (gain (k:=k) d l) := by
  constructor
  · have := h.outer
    simp [gain,this.ne']
  intro S _
  unfold gain
  split
  next a =>
    obtain ⟨fit,cap,_,ht⟩ := h.space a
    exact Core.large_layer h.inner o z fit cap h.depth h.count le_rfl ht.le
  exact Core.trivial_layer h.inner z (by unfold capacity; exact Nat.one_le_pow _ _ (by decide))

lemma log_margin (p : 0 < k) (s : (k+1)*L ≤ t) (u : L < t) :
    log (t:ℝ) ≤ log ((t-L:ℕ):ℝ) + 1/k := by
  have pk : 0 < (k:ℝ) := by positivity
  have pt : 0 < (t:ℝ) := Nat.cast_pos.mpr (by omega)
  have pl : 0 < ((t-L:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt u)
  have a := log_le_sub_one_of_pos (div_pos pt pl)
  rw [log_div pt.ne' pl.ne'] at a
  have q : (t:ℝ) / (t-L:ℕ) ≤ 1 + 1/k := by
    rw [div_le_iff₀ pl,Nat.cast_sub u.le]
    have b : ((k:ℝ)+1)*L ≤ t := by exact_mod_cast s
    field_simp
    linarith
  linarith

lemma log_power {i : ℕ} (p : 0 < i) (s : i ≤ 2^k) : log (i:ℝ) ≤ k := by
  have g : (i:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast s
  have a := log_le_log (by positivity) g
  rw [log_pow] at a
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
    (Nat.cast_nonneg (α:=ℝ) k)]

lemma Shape.log_gain_at {R : ℕ} (pos : 0 < R) (rc : R+1 ≤ 2^l) (h : Shape k d l) (S : Sets k) :
    (d:ℝ)*(S.card-1:ℝ)*log 2 + d/2*log d ≤
      log (gain d l S) + d/(R:ℝ) + 2*d*k*weight S := by
  have kp := h.outer
  have dp := h.inner
  by_cases a : k ≤ 4*S.card
  · obtain ⟨_,_,u,v⟩ := h.space_at pos rc a
    have q := log_margin pos u v
    have ht : 1 ≤ S.card := by omega
    have eq : log (capacity S:ℝ) = (S.card-1:ℝ)*log 2 := by
      rw [capacity,Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_sub ht,Nat.cast_one]
    rw [eq] at q
    have pos : 0 < ((capacity S-window l:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt v)
    rw [gain,if_pos a,log_mul (by positivity) (signBound_pos dp).ne',log_pow,log_signBound dp]
    apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (weight_nonneg S))
    have z := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) d)
    simp only [div_eq_mul_inv] at z ⊢
    linarith only [z]
  rw [gain,if_neg a,log_one,zero_add]
  have dl : d ≤ 2^k :=
    le_trans (show d ≤ 2^l by have := h.card; omega)
      (Nat.pow_le_pow_right (by decide) (by have := h.scale; omega))
  have dl' := log_power dp dl
  have ht : (S.card:ℝ) ≤ k := by exact_mod_cast (show S.card ≤ k by omega)
  have upper : (S.card-1:ℝ)*log 2 ≤ k := by
    have log2 := log_nonneg (by norm_num : (1:ℝ) ≤ 2)
    linarith [mul_le_mul_of_nonneg_right ht log2,
      mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2))
        (Nat.cast_nonneg (α:=ℝ) k)]
  apply le_add_of_nonneg_of_le (by positivity)
  have v := mul_le_mul_of_nonneg_left (weight_one (S:=S) (by omega))
    (by positivity : 0 ≤ (2:ℝ)*d*k)
  linarith only [v,mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℝ) d),
    mul_le_mul_of_nonneg_left dl' (Nat.cast_nonneg (α:=ℝ) d),
    (by positivity : 0 ≤ (d:ℝ)*k)]

lemma Shape.log_gain (h : Shape k d l) (S : Sets k) :
    (d:ℝ)*(S.card-1:ℝ)*log 2 + d/2*log d ≤
      log (gain d l S) + d/(k:ℝ) + 2*d*k*weight S := by
  exact h.log_gain_at h.outer (by have := h.card; omega) S

theorem finite {n bits z : ℕ} (h : Shape k d l) (o : HadamardOrder d) (a : Tail k)
    (room : 2^k*(d+3+z)+5+4*bits ≤ n) (bank : 1+2^k*(d+3+z) ≤ 2^bits) :
    (2:ℝ)^k * (d*(k/2-1:ℝ)*log 2 + d/2*log d - 3*d/(k:ℝ)) ≤
      (2:ℝ)^k * log 2 + log (bStar n:ℝ) := by
  apply (total h.outer a h.log_gain).trans
  exact log_interval (h.layers o z) h.positive (bits:=bits)
    (by rwa [Core.layer_card]) (by rwa [Core.layer_card])

end
end BD.Cube
