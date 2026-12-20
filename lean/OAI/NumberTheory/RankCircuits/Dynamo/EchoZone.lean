/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.LabelMesh

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open RP


/-- Room in history for a zone with echo on all moves. -/
structure EchoZone (S : V.Pt) (a : Hist) : Prop where
  engine : D.Engine S
  safe : a.Safe 270
  echo {h c r} : a.Zone 270 h → a.Zone 270 (h.snoc c) → (h.snoc c).Fresh r →
    D.Echo r (D.start S h) (D.stepMap h c)

variable {D} {S : V.Pt}

private theorem pair_le {s : 𝕜} {h c} {X Y X' Y' : V.Pt}
    (x : Close s X' (D.stepMap h c X)) (y : Close s Y' (D.stepMap h c Y)) :
    X'.d Y' ≤ₐ[s] X.d Y := by trop [D.step_d h c X Y,x.d y]

namespace Engine

variable (p : D.Engine S)
include p

private theorem lift_chord {h : Hist} {c r}
    (o : (h.snoc c).OK) (z : (h.snoc c).Fresh r)
    (e : D.PrimaryEcho S h c r)
    (eq : ∀ a b,
      (D.primary S (h.snoc c) r a).d (D.primary S (h.snoc c) r b) =ₐ[rQ 280]
        (D.primary S h r a).d (D.primary S h r b))
    (x) :
    Close (rQ 280)
      (D.chord S (h.snoc c) r x)
      (D.stepMap h c (D.chord S h r x)) := by
  rw [chord_eq]
  refine Close.of_short (ratio x).1 (ratio x).2 (by trop [p.primary_bound o z x.a x.b]) ?_ ?_
  · have d := pair_le (e.close x.a) (Close.refl (D.stepMap h c (D.chord S h r x)))

    rw [chord_eq] at d ⊢
    rw [Pt.d_comm (D.primary S h r x.a),Pt.d_seg_start _ _ (ratio x).1 (ratio x).2] at d
    xtrop [ratio x,eq x.a x.b]
  · have d := pair_le (e.close x.b) (Close.refl (D.stepMap h c (D.chord S h r x)))
    rw [chord_eq] at d ⊢
    rw [Pt.d_comm (D.primary S h r x.b),Pt.d_seg_end _ _ (ratio x).1 (ratio x).2] at d
    xtrop [ratio x,eq x.a x.b]

theorem rp_pick : ∃ a, D.EchoZone S a := by
  obtain ⟨a,ok,e⟩ := p.first_pick
  have m := primaryMesh (show 200 < 280 by decide)
  obtain ⟨b,safe,sub,eq⟩ := ok.pick (by decide) (by decide) (m.prod m)
    (fun h r x => (D.primary S h r (ifst x)).d (D.primary S h r (isnd x)))
    (by legal)
    (by code_via [D.codeStart S]; intro i j e; unfold primary; rw [e])
    (fun _ o _ _ l x y _ => (p.row o l x y).2.1 ..)
    (by intro h o r z x; trop [p.primary_bound o z (ifst x) (isnd x)])
    (fun _ o _ z _ _ k =>
      (p.primary_near o z (by decide) k.1).d (p.primary_near o z (by decide) k.2))
    (fun _ _ _ w v z _ => pair_le ((e w v z).close _) ((e w v z).close _))

  have ch {h c r} (w : b.Zone 280 h) (v : b.Zone 280 (h.snoc c)) (z : (h.snoc c).Fresh r) :=
    p.lift_chord (safe v) z (e (sub w) (sub v) z)
      (fun x y => by simpa using eq w v z (ipair x y))

  have n := chordMesh (show 200 < 270 by decide)
  obtain ⟨k,s,t,F⟩ := safe.pick (by decide) (by decide) (n.prod n)
    (fun h r x => (D.chord S h r (ifst x)).d (D.chord S h r (isnd x)))
    (by legal)
    (by code_via [D.codeStart S]; intro i j e; unfold chord; rw [e])
    (fun _ o _ _ l x y _ => (p.row o l x y).2.2 ..)
    (by intro h o r z x; trop [p.chord_bound o z (ifst x) (isnd x)])
    (fun _ o _ z _ _ i =>
      (p.chord_near o z (by decide) i.1).d (p.chord_near o z (by decide) i.2))
    (fun _ _ _ w v z _ => pair_le (ch w v z _) (ch w v z _))

  refine ⟨k,p,s,?_⟩
  intro h c r w v z
  have d : D.stepMap h c (D.start S h) = D.start S (h.snoc c) :=
    (D.start_snoc S (s v)).symm
  constructor
  · intro i; rw [d]
    have h := ch (t w) (t v) z i
    unfold chord at h
    trop
  · intro i j; rw [d]
    have h := F w v z (ipair i j); simp only [ifst_ipair,isnd_ipair,chord] at h
    trop
  intro _ l _ g
  rw [d]
  have h := (e (sub (t w)) (sub (t v)) z).fee l g
  unfold toll at h
  unfold charge route tag
  trop

end Engine

namespace EchoZone

variable {a h : Hist} (p : D.EchoZone S a) (w : a.Zone 260 h)

include w

theorem snoc (c) : a.Zone 270 (h.snoc c) :=
  ⟨w.1.trans (h.snoc_prefix _),by rw [Hist.len_snoc]; xrtrop +cash [w.2]⟩


include p
variable {r s : Row}

theorem step {c} (z : (h.snoc c).Fresh r) :
    D.Echo r (D.start S h) (D.stepMap h c) :=
  p.echo (w.weaken (by decide)) (snoc w _) z

theorem dup (x : h.Fresh r) (n : r ≠ s) (j) :
    D.Echo r (D.start S h) (D.duoseg s j) := by
  rw [show D.duoseg s j = D.stepMap h (.chord s j) from funext fun _ => by simp [stepMap]]
  exact p.step w (by simp [x,n])

theorem plate (x : h.Fresh r) (y : h.Fresh s) (n : r ≠ s) :
    D.Plate S (D.start S h) r s :=
  ⟨p.engine.toPhysics,
    ⟨_,D.trail_start S (p.safe (w.weaken (by decide))),by simpa,by simpa⟩,
    n,p.dup w x n,p.dup w y n.symm⟩

end EchoZone
end OAI.NumberTheory.RankCircuits.Harp.Instrument
