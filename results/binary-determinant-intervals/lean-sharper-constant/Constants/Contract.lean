import Constants.PriceMove

/-! Composition and final reduction using the checked prices. -/
namespace BD.Optim.Flex
open Real Matrix Module Finset Submodule Presentation.DetRange Flip
open scoped Classical BigOperators
noncomputable section
set_option linter.unusedSectionVars false
variable {X : Type} [Fintype X] [DecidableEq X] {A : Matrix X X ℤ}
  {d e T L Z G J N C R : ℕ}
variable {r : Rule} {l : List Rule}

theorem one_move (h : Priced C r) (s : Path C l) (hr : 1 ≤ R)
    (b : Binary A) (nz : A.det ≠ 0) (size : Fintype.card X ≤ N) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Binary B ∧ B.det ≠ 0 ∧ Fintype.card Y ≤ Fintype.card X + r.cost ∧
        (2:ℤ)^r.bonus*|A.det| ≤ (2:ℤ)^r.loss*|B.det| ∧
        exposure B C R l + reserve N C R l ≤
          exposure A C R (r::l) + reserve N C R (r::l) := by
  choose f sf ok using offer h.1 b
  obtain ⟨w,i,price⟩ := path_choice h s hr b nz size sf
  obtain ⟨label,gain⟩ := ok w i
  obtain ⟨Y,fy,dy,B,g,_,sz,bb,tr⟩ := label
  rw [←tr.det] at gain
  rw [Fintype.card_sum,Fintype.card_unit] at sz
  refine ⟨Y,fy,dy,B,bb,?_,by unfold Rule.cost;omega,gain,?_⟩
  · have u := mul_pos (show (0:ℤ) < 2^r.bonus by positivity) (abs_pos.mpr nz)
    intro z;rw [z,abs_zero,mul_zero] at gain;exact u.not_ge gain
  have cmp : exposure B C R l ≤ ∑ p ∈ divisors A.det,
        panel (min p.val C) R l (defect (move A (r:=r) w (f w i)) p) := by
    let V (p : Nat.Primes) := panel (min p.val C) R l
    have v (p : Nat.Primes) : ValidRow (back (min p.val C) R l).1 :=
      back_valid hr (fun j hj => (s j hj).1) _
    have mon (p) : V p (defect B p) ≤ V p (defect (move A (r:=r) w (f w i)) p) :=
      (v p).mono (tr.defect p)
    apply le_trans _ (sum_le_sum (s:=divisors A.det) (fun p _ => mon p))
    apply sum_le_sum_of_ne_zero
    intro p _ ne
    apply (mem_divisors nz).mpr
    apply defect_positive.mp
    by_contra! no
    apply ne
    exact (v p).first _ ((tr.defect p).trans ((defect_adjoin _ _ _ _ _).trans (by omega)))
  rw [reserve_step];omega

def total (get : Rule → ℕ) (l : List Rule) := (l.map get).sum
lemma total_cons (get : Rule → ℕ) (r : Rule) (l : List Rule) :
    total get (r::l) = get r + total get l := by simp [total]

lemma combine_gains {u v w : ℤ} {b c a d : ℕ} (u1 : 2^a*u ≤ 2^b*v) (u2 : 2^c*v ≤ 2^d*w) :
    2^(a+c)*u ≤ 2^(b+d)*w := by
  rw [pow_add,pow_add,mul_assoc,mul_assoc,mul_left_comm]
  exact (mul_le_mul_of_nonneg_left u1 (by positivity)).trans (by
    rw [mul_left_comm];exact mul_le_mul_of_nonneg_left u2 (by positivity))

theorem run_path (s : Path C l) (hr : 1 ≤ R)
    (b : Binary A) (nz : A.det ≠ 0) (size : Fintype.card X + total Rule.cost l ≤ N)
    (worth : exposure A C R l + reserve N C R l < scoreBase) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Binary B ∧ B.det ≠ 0 ∧ deficiency B R ∧
        Fintype.card Y ≤ Fintype.card X + total Rule.cost l ∧
        (2:ℤ)^total Rule.bonus l*|A.det| ≤ (2:ℤ)^total Rule.loss l*|B.det| := by
  induction l generalizing X with
  | nil =>
    exact ⟨X,inferInstance,inferInstance,A,b,nz,last_cost hr nz
      ((Nat.le_add_right _ _).trans_lt worth),Nat.le_add_right _ _,le_rfl⟩
  | cons i l ih =>
    have head := s _ (List.mem_cons_self)
    have tail : Path C l := fun j hj => s _ (List.mem_cons_of_mem _ hj)
    rw [total_cons] at size
    obtain ⟨Y,fy,dy,B,bb,nb,cb,gb,eb⟩ := one_move head tail hr b nz
      (show Fintype.card X ≤ N by omega)
    obtain ⟨Z,fz,dz,D,bd,nd,df,cd,gd⟩ := ih tail bb nb (by omega) (eb.trans_lt worth)
    rw [total_cons,total_cons,total_cons]
    exact ⟨Z,fz,dz,D,bd,nd,df,by omega,combine_gains gb gd⟩

def Route (N d R cost gain loss : ℕ) :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (A : Matrix X X ℤ),
    Fintype.card X + cost ≤ N → Binary A → A.det ≠ 0 → deficiency A d →
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (B : Matrix Y Y ℤ),
      Binary B ∧ B.det ≠ 0 ∧ deficiency B R ∧
        Fintype.card Y ≤ Fintype.card X + cost ∧ (2:ℤ)^gain*|A.det| ≤ 2^loss*|B.det|

theorem route (s : Path C l) (hr : 1 ≤ R) (ok : capacityCharge N C R d l < scoreBase) :
    Route N d R (total Rule.cost l) (total Rule.bonus l) (total Rule.loss l) := by
  intro X fi de A sz b nz df
  exact run_path s hr b nz sz ((initial_cost s hr (by omega : Fintype.card X ≤ N) b df).trans_lt ok)

lemma Route.comp {u v w x y z : ℕ} (a : Route N d e u v w) (b : Route N e R x y z) :
    Route N d R (u+x) (v+y) (w+z) := by
  intro X fi de A sz ba na df
  obtain ⟨Y,fy,dy,B,bb,nb,db,cb,gb⟩ := a _ A (by omega) ba na df
  obtain ⟨Z,fz,dz,D,bd,nd,dd,cd,gd⟩ := b _ B (by omega) bb nb db
  exact ⟨Z,fz,dz,D,bd,nd,dd,by omega,combine_gains gb gd⟩

lemma Route.lower {u v w : ℕ} (h : Route N d R u v w) (sm : C ≤ N) : Route C d R u v w :=
  fun X _ _ A sz => h X A (sz.trans sm)

lemma fromReduces {u w : ℕ} (h : Reduces N d R u w) : Route N d R u 0 w := by
  simpa only [Route,pow_zero,one_mul,Reduces] using h

end
end BD.Optim.Flex
