module

public import OAI.NumberTheory.Langlands.LatticeModifications.SealRig.Host
public import OAI.NumberTheory.Langlands.DG.DMapH
import OAI.NumberTheory.Langlands.Show
import OAI.NumberTheory.Langlands.Price.Complete

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.SealRig

open CategoryTheory Limits DG

section HostMaps

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {Q : B.I → Price D.triCat}
  {p : Enh D B.T} {F G : Enh s.S D}

lemma Displays.echo (d : Displays s F Q) (c : ∀ i, m.Complete (Q i)) :
    s.Echo m F :=
  Seal.echo_of_bounded c fun i => (d i).mapBounded

lemma Displays.orth (d : Displays s F Q) (e : Displays s G Q) :
    s.Orth F G :=
  fun i _ _ _ h k => (Q i).orth ((d i).high h) ((e i).low k)

theorem gate (z : s.Spec m) (c : ∀ i, m.Complete (Q i))
    (d : Displays s F Q) (e : Displays s G Q)
    (n : ℤ) (hn : n ≤ 0) :
    Function.Bijective ((@(s.gen.pre D).map F G).homology n) :=
  negative z (d.echo c) (e.echo c) (d.orth e) hn

theorem thru_iso (z : s.Spec m) (c : ∀ i, m.Complete (Q i))
    (d : Displays s F Q) (e : Displays s G Q)
    (a : F.comp s.gen ≅ G.comp s.gen) :
    ∃ i : F ≅ G, (s.restrict D).map i.hom = a.hom :=
  have f := d.echo c
  have g := e.echo c
  Seal.liftIso (s.restrict D) (z.bijective f f (d.orth d)) (z.bijective f g (d.orth e))
    (z.bijective g f (e.orth d)) (z.bijective g g (e.orth e)) a

omit [Stable D] in
lemma over_test (z : s.Spec m) (e : p.comp F ≅ s.test) :
    Displays s (p.comp F) B.price :=
  fun i => (z.display i).of_iso (isoH e.symm)

theorem displays_of (z : s.Spec m) (h : Host B m p Q) (e : p.comp F ≅ s.test) :
    Displays s F Q := by
  intro i
  have d := over_test z e i
  have b := h.display i
  exact {
    exact := F.exact
    charge X := (b.charge (F.ob X)).symm.trans (d.charge X)
    high _ _ a := b.high_iff.mp (d.high a)
    low _ _ a := b.low_iff.mp (d.low a)
  }

end HostMaps

section HostExtend

variable {B : SealBase} {s : Seal B} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {Q : B.I → Price D.triCat}
  {p : Enh D B.T} {F G : Enh s.S D}
  (c : ∀ i, m.Complete (B.price i)) (z : s.Spec m) (h : Host B m p Q)

include c z h

open DMap

lemma rep_ready : s.Ready m (mk p).rep (mk s.test).rep := by
  by_cases b : Nonempty B.I
  · exact Seal.ready_of_shows b h.complete c
      (fun i => shows_one.mpr ((h.display i).of_iso (hMk p).symm))
      (fun i => shows_one.mpr ((z.display i).of_iso (hMk s.test).symm))
  have := h.conservative
  exact {
    conservative := reflectsIsomorphisms_of_iso (hMk p).symm
    echo := ⟨fun _ i => (b ⟨i⟩).elim,fun _ i => (b ⟨i⟩).elim⟩
    cuts i := (b ⟨i⟩).elim
    up _ i := (b ⟨i⟩).elim
    down _ i := (b ⟨i⟩).elim
  }

lemma weak_extend (y : Diag B.K D) (a : p.comp y ≅ s.test.comp s.gen) :
    ∃ F : Enh s.S D, Nonempty (p.comp F ≅ s.test) ∧ Nonempty (F.comp s.gen ≅ y) := by
  let i : (mk p).rep.comp y ≅ (mk s.test).rep.comp s.gen :=
    (y.pre _).h.mapIso (mkRepIso p) ≪≫ a ≪≫ (s.restrict _).mapIso (mkRepIso s.test).symm
  obtain ⟨F,⟨e⟩,w⟩ := z.lift (rep_ready c z h) ⟨i⟩
  exact ⟨F,⟨(F.pre _).h.mapIso (mkRepIso p).symm ≪≫ e ≪≫ mkRepIso _⟩,w⟩

/-- Extension to a detector display target, respecting
a given seed identification on the tests. -/
theorem host_extend (y : Diag B.K D) (a : p.comp y ≅ s.test.comp s.gen) :
    ∃ F, Displays s F Q ∧ Nonempty (Extends s p y a F) := by
  obtain ⟨F,⟨e⟩,⟨i⟩⟩ := weak_extend c z h y a
  obtain ⟨j,w⟩ := thru_iso z c (over_test z e) z.display
    (eqToIso (p.comp_assoc F s.gen) ≪≫ (p.post B.K).h.mapIso i ≪≫ a)
  exact ⟨F,displays_of z h e,⟨⟨i,j,w⟩⟩⟩

end HostExtend

section Unique

open DMap

variable {B : SealBase} {s t : Seal B} {m : Seal.Mode}

lemma return_id (z : s.Spec m) {F : Enh s.S t.S} {G : Enh t.S s.S}
    (d : Displays s F t.price) (e : Displays t G s.price)
    (i : F.comp s.gen ≅ t.gen) (j : G.comp t.gen ≅ s.gen) :
    mk F ≫ mk G = 𝟙 s.S := by
  have c : Displays s (G.comp F) s.price := by
    intro a
    rw [DGCat.Obj.comp_h]
    exact (d a).trans (e a)
  have r : Displays s s.S.eta s.price := by
    intro a
    rw [DGCat.eta_h]
    exact Price.Display.refl _
  obtain ⟨u,_⟩ := thru_iso z z.complete c r
    (eqToIso (G.comp_assoc F _) ≪≫ (G.post B.K).h.mapIso i ≪≫ j ≪≫
      (eqToIso s.gen.eta_comp).symm)
  exact mk_eq.mpr ⟨u⟩

lemma host_of_spec (z : s.Spec m) : Host B m s.test s.price :=
  ⟨z.conservative,z.display,z.complete⟩

/-- Under completeness any two specifications give enhanced equivalent
seals, with control of evaluations and generators compatibly with a
chosen identification at the tests. -/
theorem unique (c : ∀ i, m.Complete (B.price i)) (z : s.Spec m) (z' : t.Spec m)
    (a : t.test.comp t.gen ≅ s.test.comp s.gen) :
    ∃ F, IsIso (DMap.mk F) ∧ Displays s F t.price ∧ Nonempty (Extends s t.test t.gen a F) := by
  obtain ⟨F,d,⟨i⟩⟩ := host_extend c z (host_of_spec z') t.gen a
  obtain ⟨G,e,⟨j⟩⟩ := host_extend c z' (host_of_spec z) s.gen a.symm
  exact ⟨F,⟨mk G,return_id z d e i.seed j.seed,return_id z' e d j.seed i.seed⟩,
    d,⟨i⟩⟩

end Unique

end OAI.NumberTheory.Langlands.LatticeModifications.SealRig
