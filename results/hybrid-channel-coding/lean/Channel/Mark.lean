import Channel.Selector

/-! A ternary mark records shifted tail coordinates modulo three.
Equality of marks on two different channels fixes the difference of the
two shifted vectors, even though neither pattern of shifts is sent. -/
namespace Channel.Minimal
open Presentation.Mesh MeasureTheory Finset
open scoped Classical
noncomputable section

variable {n k m r j s S M B : ℕ} {l u : Fin k} {h : Bank S (k+m)}
  {x y : Vec (k+m)}

def tail (n : ℕ) (h : Bank S (k+m)) (l : Fin k) (x : Vec (k+m)) :=
  fun i : Fin m => stage n h l x (Fin.natAdd k i)

def ternary (n : ℕ) (h : Bank S (k+m)) (l : Fin k) (x : Vec (k+m)) :=
  fun i : Fin m => (⟨tail n h l x i % 3,Nat.mod_lt _ (by decide)⟩ : Fin 3)

def trits (m : ℕ) : (Fin m → Fin 3) ≃ Fin (3^m) :=
  Fintype.equivFinOfCardEq (by simp)

def mark (n : ℕ) (h : Bank S (k+m)) (l : Fin k) (x : Vec (k+m)) : ℕ :=
  (trits m (ternary n h l x)).val

lemma mark_lt (n : ℕ) (h : Bank S (k+m)) (l : Fin k) (x : Vec (k+m)) :
    mark n h l x < 3^m := (trits _ _).isLt

lemma digit_three (a : mark n h l x = mark n h l y) (i : Fin m) :
    tail n h l x i % 3 = tail n h l y i % 3 :=
  congrArg Fin.val (congrFun ((trits m).injective (Fin.ext a)) i)

lemma common_change (a : mark n h l x = mark n h l y)
    (b : mark n h u x = mark n h u y) :
    tail n h l x + tail n h u y = tail n h l y + tail n h u x := by
  funext i
  have v := digit_three a i
  have w := digit_three b i
  have p := stage_range n h l x (Fin.natAdd k i)
  have q := stage_range n h l y (Fin.natAdd k i)
  have g := stage_range n h u x (Fin.natAdd k i)
  have f := stage_range n h u y (Fin.natAdd k i)
  simp only [tail,Pi.add_apply] at v w ⊢
  omega

lemma raw_mod (e : target n B h l x = target n B h l y) :
    radix n (tail n h l x) ≡ radix n (tail n h l y) [MOD modulus B l] := by
  have v := congrArg (· % stride k B) e
  have w (a : ℕ) := (Nat.mod_lt a (modulus_pos B l)).trans_le (modulus_high B l)
  simp only [target,symbol,Nat.mul_add_mod,Nat.mod_eq_of_lt (w _)] at v
  exact v

lemma transport (a : mark n h l x = mark n h l y)
    (b : mark n h u x = mark n h u y) (e : target n B h l x = target n B h l y) :
    radix n (tail n h u x) ≡ radix n (tail n h u y) [MOD modulus B l] := by
  have z := congrArg (radix n) (common_change a b)
  rw [radix_add,radix_add] at z
  have q := Nat.ModEq.add_right (radix n (tail n h u x)) (raw_mod e)
  rw [← z] at q
  exact Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) q

lemma match_tail {V : Finset (Fin k)} (ps : 0 < s) (b : 0 < B) (a : (n+1)^m ≤ B^s)
    (v : ∀ l : Fin k, ∀ i, tail n h l x i ≤ n)
    (w : ∀ l : Fin k, ∀ i, tail n h l y i ≤ n)
    (z : s ≤ V.card) (e : ∀ l ∈ V,
      mark n h l x = mark n h l y ∧ target n B h l x = target n B h l y) :
    ∃ u : Fin k, tail n h u x = tail n h u y := by
  obtain ⟨u,hu⟩ := card_pos.mp (ps.trans_le z)
  refine ⟨u,radix_inj (v u) (w u) (survive (s:=s) b ?_ V z
    (fun l hl => transport (e l hl).1 (e u hu).1 (e l hl).2))⟩
  rw [Nat.div_eq_of_lt ((radix_bound (v u)).trans_le a),
    Nat.div_eq_of_lt ((radix_bound (w u)).trans_le a)]

end
end Channel.Minimal
