module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Sticker
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Drawer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Place an exact sticker clear of a reserve.

For use in minting small movement probes even at prescribed marker. Requires no palette economics.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Stereo Filter

variable {I : Type} {s : Station I} {x : Qty} {m : I → Marker}

/-- Holdover stock at the pin. -/
structure Placeable (s : Station I) (m : I → Marker) : Prop where
  valid : ∀ᶠ i in s.U.f, (m i).For s.F ∧ (m i).word ⊆ (s.K i).tokens
  spare : RoleSpare s.U (fun i => (m i).word)
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)

/-- Find pre-marker step word of exactly the desired quantity.
Unmarked would suffice for some purposes, but here insist on all-step,
for the stronger sticker test. -/
private lemma stockpile {R}
    (stock : WellStocked s.U s.K s.F)
    (a : RoleSpare s.U R) (sx : s.F.supports x) (p : 0 ≤ x) :
    ∃ A, Usage s.U s.K s.F (fun _ => Set.univ) A ∧
    ∀ᶠ i in s.U.f, Disjoint (R i) (A i) ∧ (A i).Steps ∧ (A i).width = x ∧
      ∀ m : Marker, m.word ⊆ (s.K i).tokens → (s.K i).Before (A i) m.word := by
  obtain ⟨l,o⟩ := stock.has_opening
  have roles : ManyRoles s.U (fun _ => Set.univ) :=
    ⟨0,Eventually.of_forall fun _ n => ⟨n,trivial,le_rfl,le_rfl⟩⟩
  obtain ⟨j,d,dis⟩ := o.fresh roles a
  obtain ⟨u,y⟩ := d.bar (Wallet.const o.1 (x:=0) fun _ _ => rfl)
    (Wallet.const o.1 sx) (.of_forall fun _ => le_rfl) (.of_forall fun _ => p)
  refine ⟨_,u,?_⟩
  filter_upwards [dis,y,o.2,d.role.le] with i di b op k
  exact ⟨Finset.disjoint_of_subset_right b.1 di, Lane.bar_steps, b.2.trans (sub_zero _),
    fun m h => op.before k b.1 Lane.bar_steps.unmarked m h⟩

private lemma place_near {y} (h : s.Adjusted) (hx : s.F.White x)
    (hw : ∀ᶠ i in s.U.f, y i = x) : Near s y x where
  supports := hx.supports
  current := hw.mono fun _ e => e.symm ▸ hx.supports
  le := hw.mono fun _ e => le_of_eq e.symm
  upper _ _ hp := hw.mono fun _ e => by
    rw [e]
    exact le_trans (le_add_of_nonneg_right h.pad) (le_add_of_nonneg_right hp.le)

/-- Place a full sticker. Slot quantity literally fixed. -/
lemma Placeable.place (pin : Placeable s m) (h : s.Adjusted) (hx : s.F.White x) {R}
    (a : RoleSpare s.U R)
    (before : ∀ᶠ i in s.U.f, (s.K i).Before (R i) (m i).word) :
    ∃ B, Sticker.Lit ⟨B,m,x⟩ s ∧ (∀ᶠ i in s.U.f, (B i).width = x) ∧ Fits s B m R := by
  obtain ⟨A,u,y⟩ := stockpile h.stock a hx.supports hx.nonneg
  let B i := A i ∪ (m i).word
  have wd : ∀ᶠ i in s.U.f, (B i).width = x := by
    filter_upwards [y,pin.valid] with i yi v
    exact (Tokens.width_union (yi.2.2.2 _ v.2).disjoint).trans (by rw [yi.2.2.1, Marker.width, add_zero])
  have spare : RoleSpare s.U B := u.spare.roleSpare.union pin.spare
  refine ⟨B, ?_, wd, ⟨?_, before⟩⟩
  · refine {
      white := hx
      width := place_near h hx wd
      allowed := u.toAllowed.union ⟨pin.valid.mono fun _ v => v.2, pin.valid.mono fun _ v => v.1.2.2⟩
      marked := ?_
      gate := pin.gate
      trim := h.trim B spare
      plain := ?_
      forMark := pin.valid.mono fun _ v => v.1
      strip := ?_
      roleSpare := spare }
    · filter_upwards [y,pin.valid] with i yi v
      exact ⟨(yi.2.2.2 _ v.2).marked, v.1.1⟩
    · exact y.mono fun _ yi => yi.2.1.plain.union (Marker.plain _)
    · refine y.mono fun i yi t ht => yi.2.1 t ?_
      have ⟨ha,hb⟩ := Finset.mem_sdiff.mp ht
      exact (Finset.mem_union.mp ha).resolve_right hb
  · filter_upwards [y,before] with i yi bi
    exact Finset.disjoint_union_left.mpr ⟨yi.1.symm, bi.disjoint.symm⟩

lemma Placeable.of_final (mf : FinalMarker s.U s.K s.F m)
    (gate : ∀ᶠ i in s.U.f, s.Gate (m i)) : Placeable s m :=
  ⟨mf.valid, mf.roleSpare, gate⟩

lemma Placeable.exists_final (stock : WellStocked s.U s.K s.F) :
    ∃ m, FinalMarker s.U s.K s.F m ∧ Placeable s m := by
  obtain ⟨l,h⟩ := stock.has_heading
  have grows : Tendsto (fun i => (l i).n) s.U.f atTop := h.1
  refine ⟨_,h.leading.finalMarker, of_final h.leading.finalMarker ?_⟩
  filter_upwards [grows.eventually (eventually_ge_atTop s.batch)] with i hi
  exact fun _ => hi

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
