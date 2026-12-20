import Channel.PolyPacket

/-! The decoder is a finite integer scan. It has no search over real
inputs or perturbations. At a good point exactly one bin vector passes
the consistency check. -/
namespace Channel.Evaluation
open Presentation.Mesh Finset
instance dataEq (n B s k m : ℕ) : DecidableEq (Data n B s k m) := by
  letI : DecidableEq (Fin k → Fin 9) := inferInstance
  letI : DecidableEq (Fin (k+m) → Fin 2) := inferInstance
  letI : DecidableEq (Fin k → Fin (k+m) → Fin 2) := inferInstance
  letI : DecidableEq (Fin k → Fin s → Bool) := inferInstance
  unfold Data Presentation.Mesh.Packet
  infer_instance

open scoped Classical
noncomputable section

variable {B s k t m n S : ℕ} {σ L δ ε p : ℝ} {x y : Vec (k+m)}
  {u v : Input n k m} {z : Fin k → ℤ}

lemma close_bins (b : 0 < B) (a : Fits B s z u) (c : Fits B s z v) (l : Fin k) :
    q u (l.castAdd m) ≤ q v (l.castAdd m) + 2 := by
  let i := l.castAdd m
  have t : (0:ℤ) < width k s B := by exact_mod_cast width_pos k s b
  by_contra! h
  have e : (q v i:ℤ)+3 ≤ q u i := by exact_mod_cast (show q v i + 3 ≤ q u i from h)
  have f := mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 4 * (width k s B:ℤ))
  unfold i at f
  linarith [(a l).1,(c l).2.1]

lemma correct (b : 0 < B) (g : data B s u = data B s v)
    (a : Fits B s z u) (c : Fits B s z v) (l : Fin k) (p : l ∉ u.2.2) :
    sample B s (tail u) (l.val+1) = sample B s (tail v) (l.val+1) := by
  have t : u.2 = v.2 := congrArg (fun x => x.1.2.2) g
  have h : l ∉ v.2.2 := by rwa [← t]
  have w : word n B s l (q u + jump u l) = word n B s l (q v + jump v l) := by
    obtain ⟨e,g⟩ := (a l).2.2 p
    obtain ⟨i,j⟩ := (c l).2.2 h
    omega
  have y := congrArg (· % width k s B) w
  simp only [word,Nat.mul_add_mod,Nat.mod_eq_of_lt (small s l _ b),
    tail_add] at y
  have j : shiftedTail u l = shiftedTail v l := by unfold shiftedTail jump; rw [t]
  have r : carries B s (tail u) (shiftedTail u l) = carries B s (tail v) (shiftedTail v l) :=
    congrArg (fun x => x.2 l) g
  change sample B s (tail u + shiftedTail u l) (l.val+1) =
    sample B s (tail v + shiftedTail v l) (l.val+1) at y
  rw [j] at r y
  exact cancel b r _ y

theorem unique (b : 0 < B) (g : data B s u = data B s v)
    (a : Fits B s z u) (c : Fits B s z v) (w : s ≤ u.2.2ᶜ.card) :
    u = v := by
  have e : tail u / B^s = tail v / B^s := by rw [← high B s u,g,high]
  have j := recover u.2.2ᶜ w e (fun l h => correct b g a c l (mem_compl.mp h))
  have y : (fun i : Fin m => q u (Fin.natAdd k i)) =
      (fun i : Fin m => q v (Fin.natAdd k i)) := radix_inj
    (fun i => Nat.le_of_lt_succ (u.1 _).isLt) (fun i => Nat.le_of_lt_succ (v.1 _).isLt) j
  refine Prod.ext ?_ (congrArg (fun x => x.1.2.2) g)
  funext i
  apply Fin.ext
  change q u i = q v i
  cases i using Fin.addCases with
  | left l =>
    have f : q u (l.castAdd m) % 9 = q v (l.castAdd m) % 9 :=
      congrArg (fun x => (x.1.2.1 l).val) g
    have := close_bins b a c l
    have := close_bins b c a l
    omega
  | right l => exact congrFun y l

def scan (w : Data n B s k m) (z : Fin k → ℤ) (i : Fin (k+m)) : ℕ :=
  ∑ a : Fin (k+m) → Fin (n+1),
    if data B s (a,w.1.2.2) = w ∧ Fits B s z (a,w.1.2.2) then (a i).val else 0

theorem scan_eq (b : 0 < B) (a : Fits B s z u) (w : s ≤ u.2.2ᶜ.card) :
    scan (data B s u) z = q u := by
  funext i
  unfold scan
  rw [sum_eq_single u.1]
  · exact if_pos (show data B s (u.1,(data B s u).1.2.2) = data B s u ∧
      Fits B s z (u.1,(data B s u).1.2.2) from ⟨rfl,a⟩)
  · intro j _ h
    exact if_neg fun t => h (congrArg Prod.fst (unique b t.1.symm a t.2 w).symm)
  exact fun v => (v (mem_univ _)).elim

end
end Channel.Evaluation
