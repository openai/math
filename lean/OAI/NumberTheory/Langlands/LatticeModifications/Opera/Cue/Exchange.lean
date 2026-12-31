module

public import OAI.NumberTheory.Langlands.LatticeModifications.Opera.Cue
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Swing
import OAI.NumberTheory.Langlands.LatticeModifications.CrownSwing
import OAI.NumberTheory.Langlands.LatticeModifications.Diadem.Match

/-! Exchange setting for use in the chamber comparison. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}


open Sunset.Tables _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

namespace Cue

variable (u : Cue l)
variable {q : l.Quake} {h : q.SoundWave}

abbrev rattle (q : l.Quake) (h) (o : u.Opens q h) : (q.form h).Rattle :=
  (u.diadem q h).rattle o

/-- Pivot in this rattle. The `back` correspondence of the
given pivot and swing correspondence of hot are defeq at
concrete data. -/
abbrev hot (q : l.Quake) (h) (b : q.shape.Pivot)
    (o : u.Opens q h) : (u.rattle q h o).Hot :=
  ⟨(), b.data, (u.diadem q h).rattle_some o b⟩

open AG in
theorem hot_swingCorr
    [BM (Space l.ground.k)] [Biv (Space l.ground.k)]
    [Crossing p l.ground.k S.n S.Emb]
    (b : q.shape.Pivot) (o : u.Opens q h) :
    (u.hot q h b o).swingCorr = b.back l := rfl

lemma rattle_match (o : u.Opens q h) :
    (u.rattle q h o).Match (u.A q h) (u.A _ (h.bank true)) :=
  (u.diadem q h).rattle_match o

namespace Splits

variable {u} {b : q.shape.Pivot} (s : u.Splits q b)

include s

lemma opens (h : q.SoundWave) : u.Opens q h := by
  obtain ⟨e,he⟩ := s.split
  exact fun _ => .inr ⟨_,_,e,b.adjacent,he⟩

lemma rattle_exact (o : u.Opens q h) :
    (u.rattle q h o).Exact (u.A q h).N := by
  let D := u.diadem q h
  let map : Unit × S.clock.Panel → Option ℕ+ := fun i => u.stamp.N i.1 i.2
  rintro ⟨⟩ a ha
  have e : a = b.data :=
    Option.some.inj (ha.symm.trans (D.rattle_some o b))
  subst a
  exact ⟨(congrArg map (D.rattle_left o (i := ()) b)).trans s.x,
    (congrArg map (D.rattle_right o (i := ()) b)).trans s.y⟩

end Splits

/-- Palette settings. -/
theorem meets (k : Crown (u.diadem q h))
    (H : (u.diadem q h).Header k.opens) (aligned : k.Aligned H)
    {f g v : Face} {a c t : Schedule S.clock}
    (a' : Bank f a v t false) (c' : Bank g c v t true)
    (hd : (q.bankDial h false f a).Valid)
    (bright : q.Brackets v (t.paint v)) :
    H.Meets (q.bankDial h false f a) (q.bankDial h true g c)
      (u.mix H v t) (f.extendTo v) (g.extendTo v) := by
  have left :
      ((u.A q h).chamber (q.bankDial h false f a)).Into (u.mix H v t)
        (f.extendTo v) :=
    H.left _ _ _ rxExtend_nonneg (rxExtend_lit a'.subset)
      (dyer_bank h false a t a'.subset a'.side a'.color)
  refine ⟨?_, fun _ => id, id, left, rxExtend_nonneg, fun _ => rxExtend_lit c'.subset, ?_⟩
  · have body := k.epoch.body
    refine H.valid_edition _ body aligned.valid ?_ ?_ (Ordnance.chamber_valid body hd) left
    · obtain ⟨i⟩ := hd.nonempty
      exact ⟨⟨i, a'.subset i.2⟩⟩
    · intro x hx
      apply (q.rise h).bright_split (fun _ => t.paint v x)
      exact fun _ => bright _ hx
  · intro O X hx x
    exact H.blue _ X hx _ _ (dyer_bank h true c t c'.subset c'.side c'.color x)

lemma left {x : (q.bank false).Pair} {y : q.Pair} (e : (Jog.cross false false).Rel x y) :
    u.call _ (h.bank false) x = u.call q h y := by
  obtain ⟨hl,hs⟩ := e
  have es : x.string false = y.string false :=
    Tags.String.ext (funext fun _ => hs.lat _ _ rfl) (funext hs.aux)
  show Ordnance.Call.mk .. = Ordnance.Call.mk ..
  congr 1
  · let C := (q.rise h).scene (q.rise h).base (fun _ => q.tag)
    have hp := congrArg (fun s : q.String false => (C.costume fun _ => s).pilot) es
    exact hp
  · let dd := l.setting Unit
    let := dd.action
    exact congrArg (fun a => dd.plaques.diagram (fun _ => a)) hl

theorem right (o : u.Opens q h) (fit : u.Fits q)
    {x : (q.bank true).Pair} {y : q.Pair} (e : (Jog.cross false true).Rel x y) :
    (u.rattle q h o).Responds id (u.call _ (h.bank true) x) (u.call q h y) := by
  obtain ⟨hl,hs⟩ := e
  let g := q.rise h
  let D := u.diadem q h
  let z : g.Tags := fun _ => q.tag
  let Y : g.Sites z := fun _ => y
  refine ⟨l.field, u.t, g.scene g.base z, g.scene g.top z,
    Scene.costume _ (Rise.strings g.base Y),
    Scene.costume _ (fun _ => x.string false), g.stone z Y,
    u.stamp.active _ _ _ _ fit, u.stamp.active _ _ _ _ fit,
    (fun j => (D.rattle_tag o z j).symm), ?_, ?_, rfl⟩
  · have e : x.string false = y.string true :=
      Tags.String.ext (funext fun _ => hs.lat _ _ rfl) (funext hs.aux)
    erw [Scene.costume_strings, Scene.costume_strings, e]
    exact D.rattle_tied o Y
  · show Ordnance.Call.mk .. = Ordnance.Call.mk ..
    congr 1
    let dd := l.setting Unit
    let := dd.action
    exact congrArg (fun a => dd.plaques.diagram (fun _ => a)) hl

end Cue
end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
