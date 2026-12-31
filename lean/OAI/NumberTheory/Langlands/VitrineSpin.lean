module

public import OAI.NumberTheory.Langlands.WireSys.Amplifier.AmpLever
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.GraphSquare
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.PackOn.Install

/-!
# The slot dictionary on arrows

Given a full dancing amplifier, present **all** viewed arrows on
wires by physical arrows with explicit battery slots. Faithful on
each chart; prefixing slots is neutral; composition, rank,
whiskering and renaming as expected. Equivalence of invariant
bank support and physical slot support.

Companion to the dictionary on cuts, `Amplifier` and
`Dances.common_chart`. See also `WireSys.Amplifier.Wheel` for `tick`, the case of
commands in the wire category. Viewer meant *pre* Era ultraproduct
(single-width porthole).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
universe u

variable {N C D : Ac.{u}} [Tensor N] [Abel C] [Abel D] [Measured C] [Measured D]
    {F : AF N C} {G : AF N D} {p : Porthole F} {q : Porthole G} {X Y Z : N}

namespace Porthole

-- cf. Diagonal.lcyl_graph at universe zero
theorem graph_tensor_left (p : Porthole F) {M : Ac.{u}} (J : AF M N)
    {X Y : M} (f : Mor (F (J X)) (F (J Y))) (Z : N) :
    p.sys.ten.lcyl Z ((J.seq F).graphSb f) =
      (J.seq ((tLeft Z).seq F)).graphSb (p.active.wl Z f) := by
  let a : AT (J.seq ((tRight Z).seq F)) (J.seq ((tLeft Z).seq F)) :=
    { app := fun W => F.map (tBraid (J W) Z).hom
      natural := fun u => by
        change F.map (J.map u ▷ₐ Z) ≫ₐ _ = _ ≫ₐ F.map (Z ◁ₐ J.map u)
        rw [← F.map_seq, ← F.map_seq]
        exact congrArg F.map (tBraid_nat ..) }
  change (a.app _).push ((p.ten.cylWireHom Z).wireSb _) = _
  rw [RawPP.Hom.wireSb_graph_seq]
  exact a.graphSb_eq _ _ (F.iso _).hom_epic (p.active.wr_braid ..).symm

theorem Emb.of_graph (s : p.Emb q) (g : Mor (G X) (G Y))
    {b} (h : s.hom.wireSb b = G.graphSb g) :
    ∃ f, s.map f = g := by
  have inj : Function.Injective (s.hom.wireSb (X := bip X Y)) := s.injective
  have ex : ∃ f, F.graphSb f = b := by
    apply F.of_complement
    · apply inj
      simp only [RawPP.Hom.wireSb_inf, RawPP.Hom.wireSb_prod, RawPP.Hom.wireSb_bot,
        RawPP.Hom.wireSb_top, h]
      exact G.graphSb_inf g
    · apply inj
      simp only [RawPP.Hom.wireSb_sup, RawPP.Hom.wireSb_prod, RawPP.Hom.wireSb_bot,
        RawPP.Hom.wireSb_top, h]
      exact G.graphSb_sup g
  obtain ⟨f,rfl⟩ := ex
  exact ⟨f, G.graphSb_inj.mp ((s.graph f).symm.trans h)⟩

theorem Emb.map_faithful (s : p.Emb q) :
    Function.Injective (s.map (X := X) (Y := Y)) := by
  intro f g h
  apply F.graphSb_inj.mp
  suffices s.sb (F.graphSb f) = s.sb (F.graphSb g) from s.injective this
  rw [graph, graph, h]

end Porthole

namespace WireSys.Amplifier

variable {S : Store} {B : ChartBook S} {K : PackOn B N}
    (A : p.sys.Amplifier K q.sys) (i : B.Chart)

section fixed

variable (f : Mor (F (K.bat i ⊗ₒ X)) (F (K.bat i ⊗ₒ Y)))

theorem graph_spin :
    G.graphSb (A.spin i f) = A.close i (((tLeft (K.bat i)).seq F).graphSb f) :=
  (Porthole.Emb.graph (A.socket i) _).symm

theorem spin_faithful : Function.Injective (A.spin (X := X) (Y := Y) i) :=
  Porthole.Emb.map_faithful (A.socket i)

theorem spin_seq (g : Mor (F (K.bat i ⊗ₒ Y)) (F (K.bat i ⊗ₒ Z))) :
    A.spin i (f ≫ₐ g) = A.spin i f ≫ₐ A.spin i g :=
  Porthole.Emb.map_seq (A.socket i) _ _

theorem spin_aid : A.spin i (aid (F (K.bat i ⊗ₒ X))) = aid _ :=
  (Porthole.Emb.hom (A.socket i)).mapWire_aid _

theorem spin_add (g : Mor (F (K.bat i ⊗ₒ X)) (F (K.bat i ⊗ₒ Y))) :
    A.spin i (f + g) = A.spin i f + A.spin i g :=
  (Porthole.Emb.hom (A.socket i)).mapWire_add _ _

theorem spin_push (b : Sb (F (K.bat i ⊗ₒ X))) :
    (A.spin i f).push (A.close i b) = A.close i (f.push b) :=
  (Porthole.Emb.push (A.socket i) ..).symm

theorem spin_pull (b : Sb (F (K.bat i ⊗ₒ Y))) :
    (A.spin i f).pull (A.close i b) = A.close i (f.pull b) :=
  (Porthole.Emb.pull (A.socket i) ..).symm

theorem spin_rk :
    (len D).rk (A.spin i f) / q.W = (len C).rk f / p.W := by
  have h : (A.spin i f).push ⊤ = _ := (A.close_top i) ▸ A.spin_push i f ⊤
  rw [Length.rk, Length.rk, ← Mor.push_top, ← @Mor.push_top _ _ _ _ f, h]
  exact A.rk_close _ _

theorem spin_wr (Z : N) :
    q.active.wr (A.spin i f) Z =
      A.spin i (F.map (tAssoc ..).inv ≫ₐ p.active.wr f Z ≫ₐ F.map (tAssoc ..).hom) := by
  refine (Porthole.Emb.map_wr (A.socket i) f Z).symm.trans (congrArg (A.spin i) ?_)
  rw [p.leftSpectator_wr _ (A.small i), ← Mor.seq_assoc, ← AF.map_seq,
    IsoA.inv_hom, AF.map_aid, Mor.aid_seq]

theorem spin_bare (g : Mor (F X) (F Y)) :
    A.spin i (p.active.wl (K.bat i) g) = Porthole.Emb.map A.base g := by
  have h : p.sys.ten.lcyl (K.bat i) (F.graphSb g) =
      ((tLeft (K.bat i)).seq F).graphSb (p.active.wl _ g) :=
    p.graph_tensor_left (AF.id _) g _
  apply G.graphSb_inj.mp
  rw [graph_spin, ← h, close_lcyl]
  exact Porthole.Emb.graph A.base _

end fixed

-- Prefixing and renaming.

private theorem graph_rebase {L M : AF N N} (e : ∀ X, IsoA (L X) (M X))
    (nat : ∀ {X Y} (u : Mor X Y), L.map u ≫ₐ (e Y).hom = (e X).hom ≫ₐ M.map u)
    (f : Mor (F (L X)) (F (L Y))) :
    p.sys.map (e _).hom ((L.seq F).graphSb f) =
      (M.seq F).graphSb (F.map (e X).inv ≫ₐ f ≫ₐ F.map (e Y).hom) := by
  let a : AT (L.seq F) (M.seq F) :=
    ⟨fun X => F.map (e X).hom, fun u => by
      change F.map _ ≫ₐ _ = _ ≫ₐ F.map _
      rw [← F.map_seq, ← F.map_seq, nat]⟩
  apply a.graphSb_eq _ _ (F.iso _).hom_epic
  change F.map _ ≫ₐ _ = _
  rw [← Mor.seq_assoc, ← F.map_seq, IsoA.hom_inv, F.map_aid, Mor.aid_seq]

variable {i} {j k : B.Chart}

theorem spin_prefix (h : B.Split i j k)
    (f : Mor (F (K.bat j ⊗ₒ X)) (F (K.bat j ⊗ₒ Y))) :
    A.spin k (F.map (K.prepend h _).inv ≫ₐ p.active.wl (K.bat i) f ≫ₐ F.map (K.prepend h _).hom)
      = A.spin j f := by
  apply G.graphSb_inj.mp
  rw [graph_spin, graph_spin, ← A.close_install h]
  rw [PackOn.install, p.graph_tensor_left]
  refine congrArg (A.close k) (graph_rebase (p := p) (L := (tLeft _).seq (tLeft _))
    (M := tLeft _) (K.prepend h) ?_ _).symm
  intro X Y u
  change (_ ◁ₐ _ ◁ₐ u) ≫ₐ _ = _ ≫ₐ _ ◁ₐ u
  rw [PackOn.prepend_hom, PackOn.prepend_hom]
  strings

variable {A} {T : q.ten.Controller S}

theorem Dances.move_spin (d : A.Dances (.id S) T.storage)
    {m} (h : B.Sends m i j) (f : Mor (F (K.bat i ⊗ₒ X)) (F (K.bat i ⊗ₒ Y))) :
    T.stored.move m (A.spin i f) =
      A.spin j (F.map ((K.ren h).inv ▷ₐ X) ≫ₐ f ≫ₐ F.map ((K.ren h).hom ▷ₐ Y)) := by
  apply G.graphSb_inj.mp
  rw [← T.move_graph, graph_spin, graph_spin]
  refine (d.equiv h _).trans (congrArg (A.close j) (graph_rebase (p := p)
    (L := tLeft _) (M := tLeft _) (fun Z => (tRight Z).iso (K.ren h)) ?_ _))
  intro X Y u
  change (_ ◁ₐ u) ≫ₐ (K.ren h).hom ▷ₐ Y = ((K.ren h).hom ▷ₐ X) ≫ₐ _ ◁ₐ u
  strings

-- Exhaustion.

theorem Dances.cut_support_iff (d : A.Dances (.id S) T.storage) (a : A.Full)
    {b} (hb : S.Bank b) (x : Sb (G X)) :
    T.Supports b x ↔ ∃ i, B.loc i ≤ b ∧ ∃ y, A.close i y = x := by
  constructor
  · intro h
    obtain ⟨i,hb,h⟩ := d.common_chart a hb (fun _ : Unit => x) (fun _ => h)
    exact ⟨_,hb,h ()⟩
  · rintro ⟨i,hi,y,rfl⟩
    exact (d.support i y).mono hi

theorem Dances.arrow_support_iff (d : A.Dances (.id S) T.storage) (a : A.Full)
    {b} (hb : S.Bank b) (g : Mor (G X) (G Y)) :
    T.stored.Supports b g ↔ ∃ i, B.loc i ≤ b ∧ ∃ f, A.spin i f = g := by
  rw [← T.supports_graph_iff, d.cut_support_iff a hb]
  constructor
  · rintro ⟨i,hi,y,h⟩
    exact ⟨_,hi,Porthole.Emb.of_graph (A.socket i) g h⟩
  · rintro ⟨i,hi,f,rfl⟩
    exact ⟨_,hi,_,(A.graph_spin i f).symm⟩

open Filter

theorem Full.eventually_spin (a : A.Full) (g : Mor (G X) (G Y)) :
    ∀ᶠ i in B.tails, ∃ f, A.spin i f = g := by
  refine (a.eventually_close (G.graphSb g)).mono ?_
  rintro i ⟨y,h⟩
  exact Porthole.Emb.of_graph (A.socket i) g h

end WireSys.Amplifier

end OAI.NumberTheory.Langlands
