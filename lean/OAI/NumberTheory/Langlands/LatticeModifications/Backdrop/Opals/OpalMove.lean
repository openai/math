module

public import OAI.NumberTheory.Langlands.LatticeModifications.OpalTreasury
public import OAI.NumberTheory.Langlands.LatticeModifications.CandelMove
import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Clasp.Idem
import OAI.NumberTheory.Langlands.LatticeModifications.VendorFlag

/-!
# Horizontal matching
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals

open scoped Ac
open Supply PIT Emission Filter

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {W : WireSys B.N}
variable {g : Foundry B S} {s : g.Shop} {x : Tailor W}
  {I : Type} {U : UFrame I} {W' : I → WireSys B.N} {y : ∀ i, Tailor (W' i)}
  {v : x.a.View} {v' : ∀ i, (y i).a.View}
  {o : B.Opals S W} {p : ∀ i, B.Opals S (W' i)}
  {t : (x.actor s).Tour v (T := fun i => B.script S (W' i)) (fun i => (y i).actor s) v'}
  {j : W.Junction W'}

def Covers (t : (x.actor s).Tour v (T := fun i => B.script S (W' i))
    (fun i => (y i).actor s) v') (j : W.Junction W') : Prop :=
  ∀ (X : B.N) (a : W.pred X) b, j.rel a b →
    t.wind.Tracks X.op ((x.special v).sp (W.toOp _ a))
      (fun i => ((y i).special (v' i)).sp ((W' i).toOp _ (b i)))

variable [Serre.Available.{0}]
  {r : (B.script S W).Record}
  {r' : Theme.Records (fun i => B.script S (W' i))}
  {φ : Foot (((x.actor s).year v).rod r) U
    ((Costume.Yearly.years (T := fun i => B.script S (W' i)) (fun i => (y i).actor s) v').rod r')}
  (k : s.Official)
  (d : x.Conductive) (a : (x.actor s).Staffed)
  (e : ∀ᶠ i in U.f, (y i).Conductive ∧ ((y i).actor s).Staffed)
  (h : j.Valid U) (l : Covers t j) (z : o.Through j p)
  (lucky : t.Ticket φ)
include k d a e h l z lucky

private lemma peg_tints (c w) :
    (φ.lens.clasp (φ.src.cross (g.coin w))).Tints
      ((x.a.eye v).eval.map (o.peg g x c w)).range
      (fun i => (((y i).a.eye (v' i)).eval.map ((p i).peg g (y i) c w)).range) := by
  let P := (x.special v).sp (g.dye w (o.gem c w))
  let Q i := ((y i).special (v' i)).sp (g.dye w ((p i).gem c w))
  have tr : t.wind.Tracks (g.coin w) P Q :=
    l _ _ _ (h.cyl (g.ribbon.v w).unop (z.gem h c w))
  have eq : ((x.a.eye v).eval.map (o.peg g x c w)).range = P := o.peg_range k d a c w v
  rw [eq]
  exact ((lucky.tracks_iff ..).mp tr).congr (e.mono fun i ei =>
    ((p i).peg_range k ei.1 ei.2 c w (v' i)).symm)

lemma matches_peg (c w) :
    φ.lens.Pas (φ.src.cross (g.coin w)) (φ.src.cross (g.coin w))
      (o.peg g x c w) (fun i => (p i).peg g (y i) c w) := by
  obtain ⟨X,f,m,b⟩ := o.peg_ker k d a c w
  have tint := (φ.src.map f).rel.clasp.tint_range φ.lens.scales.exact
  refine Heart.Clasp.rel_idem φ.lens.scales.exact
    (f := (x.a.eye v).eval.map (o.peg g x c w))
    (f' := fun i => ((y i).a.eye (v' i)).eval.map ((p i).peg g (y i) c w))
    ?_ ?_ (peg_tints k d a e h l z lucky c w)
    (k := fun i => (((y i).a.eye (v' i)).eval.map ((y i).wire.map f)).range) ?_ ?_
  · rw [← AF.map_seq, o.peg_idem k d a]
  · filter_upwards [e] with i ei
    rw [← AF.map_seq, (p i).peg_idem k ei.1 ei.2]
  · rw [b]
    exact tint
  · filter_upwards [e] with i ei
    obtain ⟨Y,f',m',b'⟩ := (p i).peg_ker k ei.1 ei.2 c w
    rw [b']
    exact ((g.pinboard.flag w).range
      ((y i).wire.toAF.seq ((y i).a.eye (v' i)).eval) m m').imp
      (fun h => ⟨le_rfl,h⟩) (fun h => ⟨le_rfl,h⟩)

/-- Horizontal matching: every ticket twinkles, given agreement of opals
along a covered physical junction. -/
theorem twinkle (F₀) :
    XP.Twinkle φ F₀ ((o.treasury s x).torch v)
      (fun i => ((p i).treasury s (y i)).torch (v' i)) :=
  lucky.twinkle (e.mono fun _ ei => ei.2) F₀ (o.treasury s x)
    (fun i => (p i).treasury s (y i))
    (fun A _ _ _ c => matches_peg k d a e h l z lucky c (r.tray.currencyWord A))

end OAI.NumberTheory.Langlands.LatticeModifications.Backdrop.Opals
