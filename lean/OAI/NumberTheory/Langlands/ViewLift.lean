module

import OAI.NumberTheory.Langlands.AG.AffSpace.Geometry
public import OAI.NumberTheory.Langlands.AG.GD.Pin
public import OAI.NumberTheory.Langlands.LatticeModifications.View
public import OAI.NumberTheory.Langlands.LatticeModifications.MatricesWindow
import OAI.NumberTheory.Langlands.AG.StagePerfect
import OAI.NumberTheory.Langlands.LatticeModifications.Affine
import OAI.NumberTheory.Langlands.LatticeModifications.Effective
import OAI.NumberTheory.Langlands.AG.PerfectionScheme
import OAI.NumberTheory.Langlands.LatticeModifications.IsoJetLevels

/-! # Lifting the approximation torsor to a lattice -/

noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.AG.Gr.Ac

open Space

variable {k : Type} [CommRing k] {G U B S : Space k} [Gr G] {a : Ac G U} {u : U ⟶ B}

public lemma IsTorsor.pull (h : a.IsTorsor u) (f : S ⟶ B) :
    (a.pb h.inv f).IsTorsor (pb.snd u f) where
  inv _ _ _ := rfl
  unique x y e := by
    obtain ⟨g,hg,hu⟩ := h.unique _ _ (x.property.trans ((congrArg f.app e).trans y.property.symm))
    exact ⟨g,Subtype.ext (Prod.ext hg e), fun _ h => hu _ (congrArg (·.val.1) h)⟩
  surj := by
    intro _ x
    refine ZLocal.mono (h.surj (f.app x)) ?_
    rintro _ φ ⟨y,e⟩
    exact ⟨⟨(y,_),e.trans (f.naturality φ x).symm⟩,rfl⟩

end OAI.NumberTheory.Langlands.AG.Gr.Ac

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space Gr

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [ZeroCast k p] [PerfectRing k p]
  (n : ℕ) (E : Type) [Finite E]

namespace isoJet

open Langlands

public def pin {l : ℕ∞} (hl : 0 < l) : (gd p k n E l).Pin (jetPerf p k n E l) where
  x := latSpace.stdHom ..
  arrow := jetPerf.arrow _ _ _ _ hl
  src := jetPerf.src_arrow _
  tgt := jetPerf.tgt_arrow _
  one := jetPerf.arrow_one _
  mul := jetPerf.arrow_mul _
  full a e f := by
    obtain ⟨g,h⟩ := jetPerf.arrow_surj hl e f
    exact ⟨g,h,fun _ h' => (jetPerf.arrow_square hl).app_ext (h'.trans h.symm) rfl⟩
  surj := by
    intro A x
    let s := latSpace.stdHom p k n E
    have h : ZarSurj (ends p k n E l) := ends_zarSurj
    refine ZLocal.mono (h (x,s.app ⟨⟩)) ?_
    rintro B φ ⟨a,e⟩
    exact ⟨⟨(a,⟨⟩),(congrArg Prod.snd e).trans (s.naturality φ ⟨⟩).symm⟩,congrArg Prod.fst e⟩

end isoJet

namespace View
variable {p k n E} (D : View p k n E)

public abbrev Port :=
  pb (D.r.π.perfection p) (D.h.perfection p)

omit [ZeroCast k p] [PerfectRing k p] [Finite E] in
public lemma usch : IsScheme D.r.U := D.r.isOpen.scheme

omit [Finite E] in
public lemma torsor :
    (D.r.a.perfection p).IsTorsor (D.r.π.perfection p) := by
  have := D.usch
  exact D.r.torsor.after_perfection p

public abbrev turn : Ac (jetPerf p k n E D.l) D.Port :=
  (D.r.a.perfection p).pb D.torsor.inv _

public abbrev brand := isoJet.pin p k n E D.pos

/-- Frame lift along a homomorphism of jet groups (e.g., for rank one, Teichmüller). -/
@[expose] public def LiftAlong {l : ℕ} (pos : 0 < (l : ℕ∞))
    (v : jetPerf p k n E D.l ⟶ jetPerf p k n E l)
    (t : D.S ⟶ latSpace p k n E) : Prop :=
  ∃ a : D.Port ⟶ isoJet p k n E l,
    a ≫ isoJet.src .. = pb.snd .. ≫ t ∧
    a ≫ isoJet.tgt .. = toPt _ ≫ latSpace.stdHom .. ∧
    ∀ ⦃A⦄ (g : jetPerf p k n E D.l A) (x y : D.Port A),
      y.val.2 = x.val.2 → y.val.1 = (D.r.a.perfection p).act g x.val.1 →
      ∃ e, a.app y = isoJet.follow (a.app x) ((jetPerf.arrow _ _ _ _ pos).app (v.app g)) e

public lemma liftAlong {l : ℕ} (pos : 0 < (l : ℕ∞))
    {v : jetPerf p k n E D.l ⟶ jetPerf p k n E l} (hv : IsHom v) :
    ∃ t, D.LiftAlong pos v t := by
  have := D.usch
  have := D.qp
  obtain ⟨A,⟨i⟩⟩ := D.affine.perfection p
  have := (isPerfect_spec p A).mp ((OpenImm.of_isIso i.hom).isPerfect p)
  obtain ⟨t,f,h,e⟩ := (isoJet.pin p k n E pos).fit_aff_along (p := p) hv
    (isoJet.effective p k n E (by exact_mod_cast pos)) i (D.torsor.pull (D.h.perfection p))
  refine ⟨t, f ≫ pb.fst .., h, hom_ext (fun _ x => (f.app x).property), ?_⟩
  intro A g x y s m
  have ey : y = D.turn.act g x := Subtype.ext (Prod.ext m s)
  subst y
  have eqn := congrArg (fun z => z.val.1) (e g x)
  exact ⟨_,eqn⟩

public lemma lift : ∃ t, D.Lifts t :=
  D.liftAlong D.pos (IsHom.id _)

public lemma zarF : Zariski D.brand.F := by unfold GD.Pin.F; infer_instance

public lemma twist {t} (h : D.Lifts t) :
    ∃ r, D.brand.ac.IsTwist D.turn D.brand.π (isoJet.ray t D.l) r := by
  have := D.qp
  have := D.usch
  have := D.zarF
  apply D.brand.twist (D.torsor.pull _)
  obtain ⟨a,hs,ht,m⟩ := h
  refine ⟨pb.lift _ _ ht,hs,?_⟩
  intro A g x
  obtain ⟨_,e⟩ := m g x (D.turn.act g x) rfl rfl
  exact D.brand.ext e

end View
end OAI.NumberTheory.Langlands.LatticeModifications
