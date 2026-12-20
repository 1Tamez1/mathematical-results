import Presentation.BoxWeighting

/-! A discrete noisy encoder. At good inputs, equal digital symbols and
compatible analog observations must force comparable inputs. -/
namespace Presentation.Mesh
noncomputable section
open scoped Classical
open Finset Antipode
variable {X Y ι : Type*}

variable {m n k r d e i : ℕ} {S : Cells Y}

variable {M : ℕ}

structure Encoder (n r m k d M : ℕ) where
  send : Point n r → Point m k
  msg : Point n r → Fin M
  bad : Finset (Point n r)
  regular : UnitSteps send
  recover : ∀ {x y}, x ∉ bad → y ∉ bad → msg x = msg y →
    Close (k+k) (send x) (send y) → Close d x y

variable (A : Encoder n r m k d M)

def Encoder.incident (z : Box m k) (x : Point n r) :=
  Close k (A.send x) (left z)

def Encoder.related (z : Box m k) := A.bad.filter (A.incident z)

lemma Encoder.choose (z : Box m k) :
    ∃ c : Fin M → Point n r,
      ∀ x, x ∉ A.bad → A.incident z x → Close d (c (A.msg x)) x := by
  have p (j : Fin M) : ∃ a : Point n r, ∀ x, A.msg x = j → x ∉ A.bad →
      A.incident z x → Close d a x := by
    by_cases q : ∃ y, A.msg y = j ∧ y ∉ A.bad ∧ A.incident z y
    · obtain ⟨y,e,b,h⟩ := q
      exact ⟨y,fun x f t u => A.recover b t (e.trans f.symm)
        ((Close.step (v:=left z) h (Close.flip u)))⟩
    exact ⟨Classical.arbitrary (Point n r),fun x e b u => (q ⟨x,e,b,u⟩).elim⟩
  choose c v using p
  exact ⟨c,fun x => v _ _ rfl⟩

lemma Encoder.hit {z : Box m k} {l : List (Point n r)} (p : induced A.send z l ≠ 0) :
    ∃ a, Inherited l a ∧ (grid n r).dim a = (grid m k).dim z ∧ A.incident z (left a) := by
  obtain ⟨a,u,v⟩ := induced_ne p
  have t := extended_dim u
  exact ⟨a,v,t.symm,(extend_close A.regular u).mono (t ▸ grid_depth m k z)⟩

def Encoder.bill (z : Box m k) (c : Fin M → Point n r) (s : List (Point n r)) :=
  (∑ j, payment d ((grid m k).dim z) (c j) s) +
  ∑ x ∈ A.related z, payment 0 ((grid m k).dim z) x s

lemma Encoder.paid (z : Box m k) :
    ∃ c, mass ((grid m k).dim z+1) (induced A.send z) ≤
      avg ((grid m k).dim z+1) (A.bill z c) := by
  obtain ⟨c,v⟩ := A.choose z
  refine ⟨c,mass_le_avg (fun _ => add_nonneg
    (sum_nonneg fun _ _ => payment_nonneg _ _ _ _)
    (sum_nonneg fun _ _ => payment_nonneg _ _ _ _)) ?_⟩
  intro l t
  obtain ⟨a,p,q,h⟩ := A.hit t
  by_cases b : left a ∈ A.bad
  · have g : left a ∈ A.related z := mem_filter.mpr ⟨b,h⟩
    refine le_add_of_nonneg_of_le (sum_nonneg fun _ _ => payment_nonneg _ _ _ _)
      ((pays p (Close.self 0 _) q).trans ?_)
    exact single_le_sum (f:=fun x => payment 0 ((grid m k).dim z) x l)
      (fun x _ => payment_nonneg _ _ _ _) g
  refine le_add_of_le_of_nonneg ((pays p (v _ b h) q).trans ?_)
    (sum_nonneg fun _ _ => payment_nonneg _ _ _ _)
  exact single_le_sum (f:=fun j => payment d ((grid m k).dim z) (c j) l)
    (fun j _ => payment_nonneg _ _ _ _) (mem_univ _)

end
end Presentation.Mesh
