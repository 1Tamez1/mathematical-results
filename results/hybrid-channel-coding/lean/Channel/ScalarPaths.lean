import Channel.ScalarCut

/-! Route all ordered pairs of a product grid by changing one coordinate
at a time. Complementary mixed vertices encode a pair without loss. -/
namespace Channel.Scalar
open Finset
open scoped Classical
noncomputable section

abbrev Grid (r q : ℕ) := Fin r → Fin q

variable {r q M : ℕ}

def mixAt (d : ℕ) (x y : Grid r q) : Grid r q :=
  fun i => if i.val < d then y i else x i

lemma swap_twice (d : ℕ) (x y : Grid r q) :
    mixAt d (mixAt d x y) (mixAt d y x) = x := by
  funext i
  simp only [mixAt]
  split <;> rfl

def switch (d : ℕ) (p : Grid r q × Grid r q) :=
  (mixAt d p.1 p.2, mixAt d p.2 p.1)

lemma switch_inj (r q d : ℕ) : Function.Injective (switch (r:=r) (q:=q) d) := by
  have inv : Function.LeftInverse (switch d) (switch (r:=r) (q:=q) d) := by
    rintro ⟨x,y⟩
    simp [switch,swap_twice]
  exact inv.injective

def boundary (s : Finset (Grid r q)) (i : Fin r) :=
  s.filter (fun x => ∃ y ∉ s, ∀ j, j ≠ i → x j = y j)

lemma crossing (s : Finset (Grid r q)) {x y : Grid r q} (a : x ∈ s) (b : y ∉ s) :
    ∃ i : Fin r, mixAt i.val x y ∈ boundary s i := by
  by_contra! h
  have inSet (d : ℕ) (u : d ≤ r) : mixAt d x y ∈ s := by
    induction d with
    | zero => simpa [mixAt] using a
    | succ d ih =>
      by_contra f
      let i : Fin r := ⟨d,u⟩
      refine h i (mem_filter.mpr ⟨ih (by omega),mixAt (d+1) x y,f,?_⟩)
      intro j ne
      have g : j.val ≠ d := fun v => ne (Fin.ext v)
      simp only [mixAt,show i.val = d from rfl,show (j.val < d+1) = (j.val < d) by
        exact propext (by omega)]
  have t : mixAt r x y = y := by funext i; simp [mixAt,i.isLt]
  exact b (t ▸ inSet r le_rfl)

def crossPairs (s : Finset (Grid r q)) (i : Fin r) :=
  univ.filter (fun p : Grid r q × Grid r q => mixAt i.val p.1 p.2 ∈ boundary s i)

lemma cross_size (s : Finset (Grid r q)) (i : Fin r) :
    (crossPairs s i).card ≤ (boundary s i).card * Fintype.card (Grid r q) := by
  rw [← card_univ,← card_product]
  apply card_le_card_of_injOn (switch i.val) _ (switch_inj r q i.val).injOn
  intro p hp
  exact mem_product.mpr ⟨(mem_filter.mp hp).2,mem_univ _⟩

lemma product_cut (s : Finset (Grid r q)) :
    s.card * sᶜ.card ≤ ∑ i : Fin r, (boundary s i).card * Fintype.card (Grid r q) := by
  have t : s ×ˢ sᶜ ⊆ univ.biUnion (crossPairs s) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    obtain ⟨i,u⟩ := crossing s hx (mem_compl.mp hy)
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨mem_univ _,u⟩⟩
  rw [← card_product]
  exact ((card_le_card t).trans card_biUnion_le).trans (sum_le_sum fun i _ => cross_size s i)

lemma cut_lower (s : Finset (Grid r q)) (small : Fintype.card (Grid r q) ≤ 4*s.card)
    (large : Fintype.card (Grid r q) ≤ 2*sᶜ.card)
    (v : ∀ i, (boundary s i).card ≤ M*q) :
    Fintype.card (Grid r q) ≤ 8*r*M*q := by
  let T := Fintype.card (Grid r q)
  by_cases z : T = 0
  · exact le_trans z.le (Nat.zero_le _)
  have f : ∑ i, (boundary s i).card * T ≤ r * (M*q*T) := by
    refine le_trans (sum_le_sum (s:=univ) (fun i _ => Nat.mul_le_mul_right T (v i))) ?_
    simp
  have p := (product_cut s).trans f
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero z)
  calc
    _ ≤ 4*s.card * (2*sᶜ.card) := Nat.mul_le_mul small large
    _ = 8*(s.card*sᶜ.card) := by ring
    _ ≤ 8*(r*(M*q*T)) := Nat.mul_le_mul_left 8 p
    _ = _ := by ring

end
end Channel.Scalar
