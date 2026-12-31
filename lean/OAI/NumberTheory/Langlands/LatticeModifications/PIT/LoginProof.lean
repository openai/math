module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Curtain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Optic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shades.Family
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShadeTools.Tools
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Reckon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.EntryAPI
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Motion
import OAI.NumberTheory.Langlands.LatticeModifications.SlideView
import OAI.NumberTheory.Langlands.Length.LengthBasic

@[expose] public noncomputable section

/-!
# A shade in air
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac Classical Topology

variable {I : Type} {M : Machine I} {s : Station I} {p q : Lamps M}

namespace Shades

namespace Sound

variable {S : Shades p q} (h : S.Sound s)

lemma down (h : S.Sound s) : Curtain.Down S s.U := h

variable [Serre.Available.{0}]

abbrev annual (h : S.Sound s) := h.down.annual

abbrev bridge (h : S.Sound s) := h.down.bridge

abbrev drain (h : S.Sound s) (a : Batch M.N) :
    Mor (airObj s p a) (h.bridge.af (airObj s q a)) :=
  h.down.drain (fun i => M.wire i (a i))

variable {a b : Batch M.N}

lemma epic : (h.drain a).Epic := h.down.epic

lemma ker : (h.drain a).ker = ((air s p).depth _).range := h.down.ker

lemma natural (f : Tape M a b) :
    h.drain a ≫ₐ h.bridge.af.map (f.airMap s q) =
      f.airMap s p ≫ₐ h.drain b :=
  h.down.natural (fun i => M.fire i (f.val i))

lemma claim [ShadeTools] {P Q} (m : S.Matches s P Q)
    (r : Receipts M a) :
    (h.drain a).push (P.airClaim s r) = h.bridge.af.sub (Q.airClaim s r) := by
  unfold bridge Curtain.Down.bridge Plate.airClaim
  erw [AnnualRelay.cut, drain, Curtain.Down.drain, ← Fuse.cut_push]
  have k : Matches (Curtain.clean S) s P Q :=
    (m.and h.down.clean_eventually).mono (fun _ a => a.2.symm ▸ a.1)
  exact (air s p).cut_congr (k.claim h.down.cleaned r)

end Sound
end Shades
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-! ## Deep claims -/

open Filter Supply
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p q : Lamps M}
  [Serre.Available.{0}] {a : Batch M.N} {r : Receipts M a} {x : Qty}

lemma Both.air {X : ∀ i, (p i).C} {P Q : ∀ i : I, Sb (X i)}
    (h : Both (p := p) s P Q) :
    (air s p).fuse.cut P = (air s p).fuse.cut Q :=
  le_antisymm ((subtle_iff_air ..).mp h.1) ((subtle_iff_air ..).mp h.2)

namespace Reckoning

variable (k : Reckoning s p x r)
include k

lemma airClaim_top : (⊤ : Plate p).airClaim s r = ⊤ :=
  k.top.air.trans ((air s p).fuse.cut_top _)

lemma airClaim_le {P Q : Plate p} (h : OrdLE s x P Q) :
    P.airClaim s r ≤ Q.airClaim s r :=
  (subtle_iff_air ..).mp (k.order h)

lemma airClaim_depth (c : Compat s p.τ) :
    ((⊤ : Plate p).push p.τ).airClaim s r = ((air s p).depth _).range := by
  refine (k.push ⊤ c).air.trans ?_
  rw [Fuse.cut_push]
  change ((air s p).fuse.map (fun i => (p i).film.depth _)).push
    ((⊤ : Plate p).airClaim s r) = _
  rw [k.airClaim_top, Fog.depth_obj, Mor.push_top]

end Reckoning

lemma Plate.airClaim_of_pointwise [ShadeTools] {P Q : Plate p}
    (r : Receipts M a)
    (h : ∀ᶠ i in s.U.f, (p i).Good ∧ ∀ A, P.cut i A ≤ Q.cut i A) :
    P.airClaim s r ≤ Q.airClaim s r := by
  apply Fog.cut_mono
  filter_upwards [h] with i hi
  apply Finset.sup_mono_fun
  intro j _
  apply Mor.push_mono
  apply Mor.push_mono
  apply ShadeTools.wr_mono hi.1
  exact Mor.push_mono _ (hi.2 _)

namespace Shades.Sound

variable {S : Shades p q} (h : S.Sound s)

omit [Serre.Available] in
lemma compat (h : S.Sound s) : Compat s p.τ :=
  h.mono fun _ c => c.wide.wr

lemma pull [ShadeTools] {P Q} (m : S.Matches s P Q)
    (k : Reckoning s p x r) :
    (h.drain a).pull (h.bridge.af.sub (Q.airClaim s r)) = P.airClaim s r := by
  rw [← h.claim m r, Mor.pull_push, h.ker, sup_eq_left, ← k.airClaim_depth h.compat]
  apply Plate.airClaim_of_pointwise
  filter_upwards [m,h] with i mi hi
  refine ⟨hi.wide, fun A => ?_⟩
  change ((p i).τ.app _).push ⊤ ≤ _
  rw [Mor.push_top]
  exact (mi A).deep_le hi

end Shades.Sound
end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
# Login via paid relays
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

variable {I D E ι κ : Type} {M : Machine I} {R : M.Revision}
    [AddCommGroup D] [AddCommGroup E]

namespace Login

variable {g : Gantry M D ι} {h : Gantry (M.revise R) E κ} {φ : D →+ E}
    (F : AF g.reader.heart.C h.reader.heart.C)

def swap (sc : F.Scales 1) (L : Login g h φ) (e : AI L.af F) :
    Login g h φ where
  af := F
  scales := sc
  iso a := (L.iso a).trans (e.app _)
  sync a b _ _ t k := by
    obtain ⟨k',z⟩ := L.sync a b t k
    constructor
    · exact k'
    · rw [IsoA.trans_hom,IsoA.trans_hom,← Mor.seq_assoc,z,
        Mor.seq_assoc,e.natural,Mor.seq_assoc]

/-- Shorter constructor, using only pairs with exactly relabeled second sheet. -/
def make (sc : F.Scales 1)
    (i : ∀ {p}, Visit g h φ p (p.relabel φ) →
      IsoA (h.reader.obj (p.relabel φ)) (F (g.reader.obj p)))
    (n : ∀ {p p'} (a : Visit g h φ p (p.relabel φ)) (b : Visit g h φ p' (p'.relabel φ))
        {f : MX M p.box p'.box} {f' : MX (M.revise R) p.box p'.box},
      MX.TwinAt g.st f f' → g.pass p p' f →
        h.pass (p.relabel φ) (p'.relabel φ) f' ∧
        h.reader.map _ _ f' ≫ₐ (i b).hom = (i a).hom ≫ₐ F.map (g.reader.map _ _ f)) :
    Login g h φ where
  af := F
  scales := sc
  iso a := by cases a.rename; exact i a
  sync a b := by
    cases a.rename
    cases b.rename
    exact fun t => n a b t

end Login

variable [Serre.Available.{0}]
    {s t : Station I} {h : Heading D ι} {k : Heading E κ}
    {o : Office M D} {n : Office (M.revise R) E} {φ : D →+ E}

/-- A paid comparison by epi ambient maps pulling the observation windows. -/
structure Plait (o : Office M D) (n : Office (M.revise R) E)
    (s t : Station I) (h : Heading D ι) (k : Heading E κ) (φ : D →+ E) where
  relay : Relay s.U o.ink t.U n.ink
  scales : relay.Scales 1
  π (a) : Mor (n.airObj t a) (relay.af (o.airObj s a))
  square {a b} {f : MX M a b} {f' : MX (M.revise R) a b} : MX.TwinAt s f f' →
    π a ≫ₐ relay.af.map (o.airMap s f) = n.airMap t f' ≫ₐ π b
  old : o.Regular s h
  new : n.Regular t k
  pulls {p} : Visit (o.gate s h) (n.gate t k) φ p (p.relabel φ) →
    relay.Matches (o.airRoom s p false) (o.airRoom s p true)
      (n.airRoom t (p.relabel φ) false) (n.airRoom t (p.relabel φ) true) (π p.box)

namespace Plait

variable (P : Plait o n s t h k φ)
    {p p' : Sheet M.N D}
    (a : Visit (o.gate s h) (n.gate t k) φ p (p.relabel φ))
    (b : Visit (o.gate s h) (n.gate t k) φ p' (p'.relabel φ))
    {f : MX M p.box p'.box} {f' : MX (M.revise R) p.box p'.box}

abbrev af := P.relay.step (amberPath o.ink) (amberPath n.ink)

include a

lemma ports : P.relay.PortsMatch (o.ports p) (n.ports (p.relabel φ)) (P.π p.box) :=
  P.pulls a

lemma image (i : Bool) :
    (P.π p.box).pull (P.relay.af.sub (o.airRoom s p i)) =
      n.airRoom t (p.relabel φ) i := by
  cases i
  · exact (P.pulls a).hi
  · exact (P.pulls a).lo

include P b

lemma pass (twin : MX.TwinAt s f f') (u : (o.lease s).pass false p p' f) :
    (n.lease t).pass false (p.relabel φ) (p'.relabel φ) f' := by
  rw [(P.old.rules a.left).pass_false_iff (P.old.rules b.left)] at u
  rw [(P.new.rules a.right).pass_false_iff (P.new.rules b.right)]
  exact fun i => Relay.sends (P.image a i) (P.image b i) (P.square twin) (u i)

def login (P : Plait o n s t h k φ) : Login (o.gate s h) (n.gate t k) φ := by
  refine Login.make P.af (P.relay.step_scales _ _ P.scales)
    (fun a => (P.ports a).iso (P.old.rules a.left).good) ?_
  intro p q a b f f' twin u
  have m := ((P.old.rules a.left).pass_false_iff (P.old.rules b.left) _).mp u
  exact ⟨P.pass a b twin u,
    ((P.ports a).flash_natural (P.ports b)
      (P.old.rules a.left).good (P.old.rules b.left).good
      (o.map f) (n.map f') (P.square twin) (m false) (m true)).symm⟩

end Plait

def Relay.stepOne (U : UFrame I) (p : I → Film) {H : I → Heart}
    (L : LightPath p H) :
    AI ((Relay.id U p).step L L) (AF.id _) :=
  (L.beam_sat U).full.preimageAI (L.beam_sat U).faithful ((Relay.id U p).compare L L)

omit [Serre.Available] in
lemma Shoal.holds {a : Batch M.N} {x} (p : Shoal s x a) :
    s.Holds a := by
  obtain ⟨_,_,z⟩ := p.width
  filter_upwards [z,p.allowed.valid] with i u v
  intro j
  rw [← (u j).1]
  exact Housed.deg (fun _ w => v (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,w⟩))

lemma Shades.Sound.twins {v w : Viewer M} {S : Shades w.lamp v.lamp} (p : S.Sound s)
    (e : w.mask = v.mask)
    {a b : Batch M.N} {f g : MX M a b} (u : MX.TwinAt (R := M.R) s f g) :
    p.drain a ≫ₐ p.bridge.af.map (v.airMap s f) = w.airMap s g ≫ₐ p.drain b := by
  have l := u.viewer (Eventually.of_forall fun _ => .refl ..) w
  have z : w.airMap s g = w.airMap s f :=
    (air s w.lamp).map_congr (l.mono fun _ k => k.eq.symm)
  rw [z, ← Viewer.tape_airMap, ← Viewer.tape_airMap, e]
  exact p.natural _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

/-!
# Login proofs
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I D E ι κ : Type} {M : Machine I} {R : M.Revision}
    [AddCommGroup D] [AddCommGroup E]
variable [Serre.Available.{0}]
    {s t : Station I} {h : Heading D ι} {k : Heading E κ}
    {φ : D →+ E}

namespace Gantry.Transit

open ULPlan

variable {o : Office M D} {d : Duplex (M := M.revise R) o.lamp E}

variable (z : Transit s h t k o d φ)

private abbrev π (o : Office M D) (R : M.Revision) (s : Station I) (a) :
    Mor ((o.toViewer.revise R).airObj s a) (o.airObj s a) :=
  (air s o.lamp).fuse.map fun _ => jump _ _

omit [Serre.Available] in
private lemma across {A : Ac} [Abel A] {x y : A} (e : x = y)
    {u : Sb x} {v : Sb y} (w : u ≍ v) : (jump y x).pull u = v := by
  subst y
  rw [jump_self,Mor.aid_pull,eq_of_heq w]

include z

private lemma pull {p} (a : Visit (o.gate s h) ((Office.mk (o.toViewer.revise R) d).gate {t with U := s.U} k) φ p (p.relabel φ)) (i) :
    (π o R s p.box).pull (o.airRoom s p i) = (Office.mk (o.toViewer.revise R) d).airRoom {t with U := s.U} (p.relabel φ) i := by
  let r := Office.forms M p.box
  let P := (Office.mk (o.toViewer.revise R) d).rate (p.relabel φ) i
  have u := a.left.swarm.toShoal.holds
  have v := (z.old.rules a.left).auth
  obtain ⟨v',raw⟩ := v.revise R
    ((z.covers.and u).mono (fun _ h => ⟨_,⟨h.1⟩,h.2⟩))

  have l := z.cut _ _ a.left.live i
  have g := z.old.reckons a.left.swarm v
  have y : o.airRoom s p i = (P.retake (M := M)).airClaim s r :=
    le_antisymm (g.airClaim_le l.1) (g.airClaim_le l.2)
  rw [y, ← (z.new.rules a.right).airClaim_eq _ v']
  change _ = (air s o.lamp).fuse.cut (P.claim (r.revise R))
  rw [Plate.airClaim, π, ← Fuse.cut_pull]
  apply Fog.cut_congr
  filter_upwards [raw,o.twin_obj z.covers u rfl] with _ w e
  exact across e (w _ P)

private lemma login :
    ∃ L : Login (o.gate s h) ((Office.mk (o.toViewer.revise R) d).gate {t with U := s.U} k) φ, L.af = AF.id _ := by
  let P : Plait o (Office.mk (o.toViewer.revise R) d) s {t with U := s.U} h k φ := {
    relay := Relay.id s.U o.ink
    scales := Relay.id_scales
    π := π o R s
    square := by
      intro a b f g u
      change _ ≫ₐ (air s o.lamp).fuse.map _ = (air s o.lamp).fuse.map _ ≫ₐ _
      rw [π, π, ← Fuse.map_seq, ← Fuse.map_seq]
      exact (air s o.lamp).map_congr
        ((u.viewer z.covers o.toViewer).mono fun _ e => e.symm.jump.symm)
    old := z.old
    new := z.new
    pulls := by
      intro p a
      constructor
      · rw [π]
        apply Fog.map_epic
        have b := o.twin_obj z.covers a.left.swarm.toShoal.holds rfl
        filter_upwards [b] with _ e
        rw [jump, dite_eq_left e.symm]
        exact IsoA.hom_epic _
      · change Mor.pull _ ((AF.id _).sub _) = _
        erw [AF.id_sub]
        exact z.pull a _
      · change Mor.pull _ ((AF.id _).sub _) = _
        erw [AF.id_sub]
        exact z.pull a _
  }
  exact ⟨P.login.swap _ (AF.scales_id _) (Relay.stepOne _ _ (amberPath o.ink)),rfl⟩

end Gantry.Transit

private lemma Gantry.Noon.login [ShadeTools] {n o} (z : Noon (M := M) s h k n o φ) :
    Nonempty (Login (R := M.R) (n.gate s h) (o.gate s k) φ) := by
  obtain ⟨_,H,m⟩ := z.shades
  let P : Plait (R := M.R) n o s s h k φ := {
    relay := H.bridge
    scales := H.annual.scales
    π := H.drain
    square u := H.twins z.mask u
    old := z.old
    new := z.new
    pulls := by
      intro p a
      have d := z.new.reckons a.right.swarm (z.new.rules a.right).auth
      exact ⟨H.epic,H.pull (m _ _ a.left.live false) d,H.pull (m _ _ a.left.live true) d⟩
  }
  exact ⟨P.login⟩

namespace Viewer.Unshaded

variable {v : Viewer M} (v₀ : v.Unshaded s h)
include v₀
omit [AddCommGroup D]

omit [Serre.Available] in
lemma glass : v.ClearGlass :=
  ⟨v₀.dark,v₀.factor⟩

lemma bounded {p} (a : Valuable (M := M) s h p) :
    v.Bounded s p.box := by
  apply (haze.finite_iff s.U _ _).mpr
  obtain ⟨c,w⟩ := v₀.capped a
  refine ⟨c,w.mono ?_⟩
  intro i l
  change (v.lamp i).ν _ ≤ c
  have r := (len _).sb_add_quot ((v.lamp i).deep (v.obj p.box i))
  rw [Lamp.ν,v₀.factor,one_mul]
  exact (le_of_le_of_eq (le_add_of_nonneg_left ((len _).nonneg _)) r).trans l

end Viewer.Unshaded

namespace Gantry.Dawn

variable {v : Viewer M} {o : Office M E} (z : Dawn s h k v o)
  {S : Shades o.lamp v.lamp} (H : S.Sound s)
  {p : Sheet M.N E} (a : Valuable (M := M) s k p) (e : p.tag.yaw = 0)
include z a e

section
omit [AddCommGroup D]
lemma high_room : o.airRoom s p false = ⊤ := by
  have d : OrdLE s p.tag.width ⊤ (o.rate p false) := by
    unfold Office.rate; rw [e]; exact z.high _ a.swarm.white
  have g := z.reg.reckons a.swarm (z.reg.rules a).auth
  exact top_unique (g.airClaim_top.ge.trans (g.airClaim_le d))

lemma low_room :
    o.airRoom s p true = ((air s o.lamp).depth _).range := by
  have d : OrdLE s p.tag.width (o.rate p true) (Plate.push ⊤ o.lamp.τ) := by
    unfold Office.rate; rw [e]; exact z.low _ a.swarm.white
  have g := z.reg.reckons a.swarm (z.reg.rules a).auth
  apply le_antisymm
  · obtain ⟨_,w⟩ := z.shades
    exact (g.airClaim_le d).trans (g.airClaim_depth w.compat).le
  · rw [← Mor.push_top, ← z.high_room a e]
    exact (z.reg.rules a).good.deep

lemma leases {p'} (a' : Valuable s k p') (e' : p'.tag.yaw = 0) (f : MX M p.box p'.box) :
    (o.lease s).pass false p p' f := by
  rw [(z.reg.rules a).pass_false_iff (z.reg.rules a')]
  rintro (_ | _)
  · rw [z.high_room a' e']
    exact le_top
  · rw [z.low_room a e, z.low_room a' e', ← Mor.range_seq, ← Fog.natural, Mor.range_seq]
    exact Mor.push_le_range ..

end
omit a e
include H

lemma optic {p : Sheet M.N D}
    (b : Visit (R := M.R) (v.gate s h) (o.gate s k) 0 p (p.relabel 0)) :
    H.bridge.Optic z.clear.glass.path (amberPath o.ink)
      (z.clear.glass.sq s p (z.clear.bounded b.left))
      (z.reg.rules b.right).good.sq
      (H.drain p.box) := by
  exact H.down.optic (z.clear.glass.hi ..) (z.clear.glass.lo ..)
    ((z.reg.rules b.right).good.sq_hi.trans (z.high_room b.right rfl))
    ((z.reg.rules b.right).good.sq_lo.trans (z.low_room b.right rfl))

def loginWith (z : Dawn s h k v o) (H : S.Sound s) : Login (R := M.R) (v.gate s h) (o.gate s k) 0 := by
  refine Login.make (H.down.α z.clear.dark z.clear.factor) (H.down.scales ..) (fun b => (z.optic H b).iso) ?_
  intro _ _ a b _ _ twin _
  have l := z.leases a.right rfl b.right rfl
  exact ⟨l _, ((z.optic H a).natural (z.optic H b)
    (H.twins z.mask twin)
    (z.clear.glass.square s _ _ _)
    ((z.reg.rules a.right).square (z.reg.rules b.right) (l _))).symm⟩

lemma iso {p : Sheet M.N D}
    (b : Visit (R := M.R) (v.gate s h) (o.gate s k) 0 p (p.relabel 0)) :
    (z.loginWith H).iso b = (z.optic H b).iso := rfl

end Gantry.Dawn

omit [Serre.Available] in
theorem loginLaw [ShadeTools] : LoginLaw where
  logins _ _ _ _ := {
    dawn z := ⟨z.loginWith z.shades.choose_spec⟩
    noon z := z.login
    transit z := z.login
  }

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
