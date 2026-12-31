module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Front
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Emboss
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.StoneRill
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Stairwell
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps

/-!
# Booster partners

A successful forecast and a stationary booster suffice for switch
partners. Shift through trials down a rill until sluggish diagonals
are faint enough, then take boosted pulses from a bank.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Front

open Filter Topology Supply
open scoped Ac

variable {I : Type} {M : Machine I} {D ι : Type}

private def Clean (G : Guard M) (r : Region M) (i) {Y}
    (g : M.Mask i → EntryCoin M i Y) :=
  ∀ j,
    let c : Car (M.R i) (M.bench i).A (deg Y) (tUnit _) (tUnit _) :=
      Car.mk (g j ≫ₐ (M.bench i).F.map (tLUnit _).inv)
    let d := c.regrade (sub_zero _).symm
    G.accepts i d ∧ (M.bench i).s.Supports (r i) d.arr

private structure Early (s : Station I) (i : I) (y : Qty)
    (m : Marker) (Y : Tokens) : Prop where
  valid : Y ⊆ (s.K i).tokens
  fits : Y.Fits s.F
  marked : (s.K i).Marked Y m ∧ m.slots = s.F.slots
  width : Y.width = y

variable [AddCommGroup D] {P : Dew M} {e : Edict M D ι} {f : Front e.st P}

theorem Success.emboss [e.st.U.CI] (h : f.Success e)
    (b : e.Basic) (boost : Booster e.st e.guard P)
    {x : ℕ → Qty} (y : ℕ → I → Qty)
    (tx : Tendsto x atTop (𝓝 0))
    (white : ∀ n, e.st.F.White (x n))
    (ty : ∀ n, Approaches e.st.U e.st.F (y n) (x n))
    (m : I → Marker) {r} (rthin : ThinZone e.st.U r) :
    Sluggish e.st.U (fun k => ∀ fee : Entry I D, fee.WhiteBlank →
      fee.year = (fun i => y (k i) i) → e.Emboss m r fee) := by
  let z := fun i => e.region i \ r i
  have zbank : BankZone e.st.U z :=
    (b.bank.and rthin).mono fun _ p => p.1.sdiff p.2
  obtain ⟨d,work⟩ := boost _ zbank
  have uniform (j : ℕ) : ∀ᶠ n in atTop, ∀ᶠ i in e.st.U.f,
      ∀ Y, Early e.st i (y n i) (m i) Y →
        Clean e.guard z i (d i Y) ∧ f.clears j i (d i Y) := by
    refine Sluggish.capture (Eventually.of_forall (fun _ => True.intro)) ?_
    intro k tk _ Y early
    have us (n) : Bud e.st (x (k n)) (Y n) m := {
      allowed := ⟨(early n).mono fun _ => Early.valid, (early n).mono fun _ => Early.fits⟩
      width := (ty _).congr ((early n).mono fun _ p => p.width.symm)
      white := white _
      marked := (early n).mono fun _ => Early.marked }
    have air := f.gust (tx.comp tk)
      (Eventually.of_forall fun n => ⟨us n,(work _ _ _ (us n)).1⟩) j
    refine Sluggish.yearly (U := e.st.U) (P := fun n i => Clean e.guard z i (d i (Y n i)) ∧
      f.clears j i (d i (Y n i))) ?_
    filter_upwards [air] with n hn
    obtain ⟨_,a,c⟩ := work _ _ _ (us n)
    filter_upwards [hn,a,c] with i hi ai ci
    exact ⟨fun j => ⟨ai j () (),ci j () ()⟩,hi⟩
  apply (Sluggish.stretch uniform).mono
  intro k _ un fee blank eq
  refine ⟨d,fun Y t ink g same => ?_⟩
  have early : ∀ᶠ i in e.st.U.f, Early e.st i (y (k i) i) (m i) (Y i) := by
    filter_upwards [t.usage.valid,t.usage.fits,ink,t.width] with i a b c j
    exact ⟨a,b,⟨c.1,c.2.1.1⟩,j.trans (congrFun eq i)⟩
  have test (j) : ∀ᶠ i in e.st.U.f, Clean e.guard z i (g i) ∧ f.clears j i (g i) := by
    filter_upwards [un j,early,same] with i q p eq
    rw [eq]
    exact q _ p
  have gd : e.guard.OK e.st.U (Pulse.shot g) :=
    (test 0).mono fun i p j _ _ => (p.1 j).1
  have us : (Pulse.shot g).Uses e.st.U z :=
    (test 0).mono fun i p j _ _ => (p.1 j).2
  have fp : FreePulse e.st fee Y :=
    ⟨t.toWordTag,blank,{t.usage with roles := .of_forall fun _ _ _ => Set.mem_univ _}⟩
  exact ⟨⟨h _ _ _ fp gd (fun j => (test j).mono fun _ => And.right),
    us.mono (.of_forall fun _ => sdiff_le),gd⟩,
    us.mono (.of_forall fun _ => by simp [z, sdiff_eq])⟩

theorem Success.partners (h : f.Success e)
    (b : e.Basic) (boost : Booster e.st e.guard P)
    (inj : e.head.Injective e.st.F)
    {o : Office M D} (p : Rill e o) (flat : Prop) :
    e.Partners flat := by
  intro A a r hr t u ht hu eq
  obtain ⟨s,v⟩ := b.stair a
  let := v.ci
  have call (w : Entry I D) (hw : Approaches e.st.U e.st.F w.year w.width)
      (d : t.width = w.width) (g : t.yaw = w.yaw) :
      Sluggish e.st.U (fun k => e.Emboss s.stamp.mark r (p.dx t k + w)) := by
    refine (h.emboss b boost (fun n i => p.width n - t.width + w.year i)
      p.small p.white ?_ s.stamp.mark hr).mono ?_
    · intro n
      have z := (Approaches.const ((p.white n).supports.sub ht.supports)).add hw
      rwa [← d,sub_add_cancel] at z
    intro k _ hk
    exact hk _ ⟨congrArg (-t.width + ·) d.symm |>.trans (neg_add_cancel _),
      congrArg (-t.yaw + ·) g.symm |>.trans (neg_add_cancel _)⟩ rfl
  obtain ⟨d,g⟩ := inj _ _ _ _ ht.supports hu.supports eq
  obtain ⟨k,_,cash,r1,r2⟩ := ((p.drift v ht.supports).and
    ((call t ht rfl rfl).and (call u hu d g))).exists_growing
  refine ⟨_,v.trial _ cash,v.start _ cash,?_,r1,r2⟩
  intro _
  change e.head.lab (p.dx t k + t) = 0
  rw [Heading.lab,(p.dx_blank t k).1,(p.dx_blank t k).2]
  simpa using b.heading.label_add 0 0 0 0

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Front
