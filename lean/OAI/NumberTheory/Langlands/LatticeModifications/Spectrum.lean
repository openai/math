module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coat.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Petition
import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Carries.Porthole
import OAI.NumberTheory.Langlands.LatticeModifications.Whisk

/-!
# Eye residues pass to kiosk readings
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter PIT
open scoped Ac

namespace Bench.Eye

variable {B : Bench} {H : Heart} {G : Type} [AddCommGroup G]
  {R : Graded B.N G}
variable (e : B.Eye H)

def Blur {p q} (f g : Mat R B.A p q) :=
  ∀ i j, e.map (f.at i j).arr = e.map (g.at i j).arr

lemma cell {p q} (f : Mat R B.A p q) (i j) :
    e.eval.map (p.incl R i) ≫ₐ e.map f.eval ≫ₐ e.eval.map (q.proj R j) =
      e.map (f.at i j).eval := by
  rw [← e.map_passive, ← e.map_passive, ← e.map_seq, ← e.map_seq, f.eval_cell]

variable {e} {p q : Pkt B.N G} {f g : Mat R B.A p q}

private lemma Blur.at (h : e.Blur f g) (i j) :
    ∃ v : Ent R e.active (p.term i) (q.term j),
      e.Carries (f.at i j) v ∧ e.Carries (g.at i j) v :=
  ⟨Car.mk _,h i j,rfl⟩

lemma Blur.eval (h : e.Blur f g) : e.map f.eval = e.map g.eval := by
  refine Pkt.cell_ext fun i j => ?_
  obtain ⟨_,a,b⟩ := h.at i j
  rw [cell,cell,a.eval,b.eval]

lemma Blur.wl (h : e.Blur f g) (r) : e.Blur (f.wl r) (g.wl r) := by
  rintro ⟨k,i⟩ ⟨l,j⟩
  by_cases eq : k = l
  · subst l
    rw [Mat.wl_same, Mat.wl_same]
    obtain ⟨_,a,b⟩ := h.at i j
    exact Eq.trans (a.wl _) (Eq.symm (b.wl _))
  rw [Mat.wl_ne _ _ _ _ eq,Mat.wl_ne _ _ _ _ eq]

lemma Blur.wr (h : e.Blur f g) (r) : e.Blur (f.wr r) (g.wr r) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  by_cases eq : k = l
  · subst l
    rw [Mat.wr_same, Mat.wr_same]
    obtain ⟨_,a,b⟩ := h.at i j
    exact Eq.trans (a.wr _) (Eq.symm (b.wr _))
  rw [Mat.wr_ne _ _ _ _ eq,Mat.wr_ne _ _ _ _ eq]

end Bench.Eye

variable {I D ι : Type} {M : Machine I} {U : UFrame I} {H : I → Heart}
  {e : ∀ i, (M.bench i).Eye (H i)}

namespace Coat.Kiosk

variable [Serre.Available.{0}] {m : Air U H} {p : Paper M.R}
variable {k : Kiosk D e m p} {x y : Sheet M.N D} {f f' : MX M x.box y.box}

lemma Sends.cell {g} (h : k.Sends x y f g)
    (eq : ∀ᶠ i in U.f, k.cell x y f i = k.cell x y f' i) : k.Sends x y f' g := by
  have a : (k.sleeve x).total _ (k.cell x y f) =
      (k.sleeve x).total _ (k.cell x y f') :=
    m.plan.map_congr_ae _ _ eq
  exact ⟨by rw [Sleeve.Sends, ← a]; exact h.sends, by rw [← a]; exact h.visible⟩

lemma map_cell (eq : ∀ᶠ i in U.f, k.cell x y f i = k.cell x y f' i) :
    k.map x y f = k.map x y f' := by
  by_cases l : k.License x y f
  · exact (l.sends.cell eq).eq.symm
  by_cases l' : k.License x y f'
  · exact (l'.sends.cell (eq.mono fun _ => Eq.symm)).eq
  rw [map,map,dite_eq_right l,dite_eq_right l']

end Coat.Kiosk

namespace PIT

def SpinTest (e : ∀ i, (M.bench i).Eye (H i)) : Turnip.ActiveTest M :=
  fun i _ _ f => (e i).map f = 0

def Reader.Float (r : Reader M D) (U : UFrame I)
    (e : ∀ i, (M.bench i).Eye (H i)) :=
  ∀ x y f g, (∀ᶠ i in U.f, ∀ j, (e i).Blur (MX.val f i j) (MX.val g i j)) →
    r.map x y f = r.map x y g

lemma Playbill.thumb_float [Dendrite] [AddCommGroup D] (B : Playbill M D ι)
    (setup : B.Setup) (basic : B.edict.Basic) (v : B.reader.Verified B.edict)
    (read : B.reader.Float U e) :
    B.GreenThumb (Turnip.cash (SpinTest e) U B.edict.melon) where
  unit _ := Dendrite.horizontal _ setup basic v fun _ => id
  agrees f g eq d p _ _ := by
    refine read _ _ _ _ ?_
    filter_upwards [eq] with i h j
    have blur : (e i).Blur (f.shoot.mx.val i j) (g.shoot.mx.val i j) := by
      intro _ _
      exact sub_eq_zero.mp (((e i).map_sub _ _).symm.trans h)
    exact (blur.wl _).wr _

end PIT

namespace Coat.Kiosk

variable [Serre.Available.{0}] {m : Air U H} {p : Paper M.R}
variable (k : Kiosk D e m p) {L : I → Heart} {n : Air U L}

lemma float : k.reader.Float U e :=
  fun _ _ _ _ h => map_cell (h.mono fun _ z => (z _).eval)

lemma float_turns (v : Reel e m p n) : (k.turns v).Float U e :=
  fun _ _ _ _ h => congrArg (v.map _ _) (k.float _ _ _ _ h)

end Coat.Kiosk

end OAI.NumberTheory.Langlands.LatticeModifications
