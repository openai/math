module

public import OAI.NumberTheory.Langlands.LatticeModifications.Synch
public import OAI.NumberTheory.Langlands.LatticeModifications.Realm
public import OAI.NumberTheory.Langlands.LatticeModifications.InterpolateRetag

/-!
Rigidity from matrix-preserved motion; ordinary retagging.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall


namespace Wall.Scene.Framed

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}
  {C C' : Scene S F} {x : C.Framed} {y : C'.Framed}

theorem pilot_rigid (h : x.data = y.data) {d : ℝ} (hd : 0 < d)
    (cg : ∀ i, Gauge.Congr (Tags.depth R.p F.K d) (x i).close (y i).close) :
    x.pilot = y.pilot := by
  have e := congrArg (S.fullAtlasEquiv F.ring).symm h
  change x.pilot.data = y.pilot.data at e
  refine Pilot.ext e (Badge.ext ?_ (funext fun i => ?_))
  · rw [← Pilot.red, ← Pilot.red, e]
  · rw [pilot_g, pilot_g, FieldOver.residueFrame, Gauge.map_comp_apply, Gauge.map_comp_apply,
      (cg i).red hd]

end Wall.Scene.Framed

namespace Crown

open FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {I : Type}
variable [Fintype I] [DecidableEq I]
variable {g : Rise l I} {D : Diadem g} (k : Crown D)

variable {z z' : g.Tags}

theorem retag (o : g.Ordinary) (hz : D.Fits z') {d : ℝ}
    (hd : 0 < d) (sync : ∀ i, TagSynch d (z i) (z' i))
    (x : g.Sites z) :
    ∃ y : g.Sites z', k.loc z x = k.loc z' y ∧
      ∀ i, Touch (Tags.depth p (Tilt p (Cp p)) d) (x i) (y i) := by
  let w := g.costume z x
  have hw (i) : (w i).string = (x i).string false :=
    congrFun (Scene.costume_strings _ _) i
  choose u hu using fun i => lift_framed hd (sync i) (w i)
  choose y hy using fun i => retagShift (L := x i) (hw i) ((o i).concord ∅)
    (by simp) (u i) (fun _ => (hu i).data)
  refine ⟨y, ?_, fun i => (hy i).touch (hu i).toAlike⟩
  change k.seat w.pilot (g.stone z x) = _
  let v : (g.scene g.base z').Framed := u
  have he := v.pilot_rigid (y := w) (funext fun i => (hu i).data) hd (fun i => (hu i).close)
  have lab : Rise.label (g := g) (z := z') y = Rise.label x :=
    funext fun i => (hy i).label
  have stone : g.stone z' y = g.stone z x := by unfold Rise.stone; rw [lab]
  rw [← stone, ← he]
  exact k.seat_eq hz y (funext fun i => (hy i).left')

section

variable {g : Rise l Unit} {D : Diadem g} (k : Crown D)
variable {z z' : g.Tags}

theorem retag_site (o : g.Ordinary) (hz : D.Fits z') {d : ℝ}
    (hd : 0 < d) (sync : TagSynch d (z ()) (z' ()))
    (x : (g.solo z).Pair) :
    ∃ y : (g.solo z').Pair, k.province.site _ x = k.province.site _ y ∧
      x.label = y.label ∧ ∀ b, Tags.String.Synch d (x.string b) (y.string b) := by
  obtain ⟨y,e,h⟩ := k.retag (z := z) o hz hd (fun _ => sync) (fun _ => x)
  refine ⟨y (), ?_, (h ()).label, fun b => ⟨(h ()).lat b, (h ()).aux b⟩⟩
  rw [k.province_site, k.province_site]
  exact e

theorem retag_at (o : g.Ordinary) {a : S.QuakeShape} (eg : g.y () = a)
    {u v : S.clock.Panel → StringTag p} (fit : D.Fits (fun _ => v))
    {d : ℝ} (hd : 0 < d) (sync : TagSynch d u v)
    (x : (a.play l u).Pair) :
    ∃ y : (a.play l v).Pair, k.province.site _ x = k.province.site _ y ∧
      x.label = y.label ∧ ∀ b, Tags.String.Synch d (x.string b) (y.string b) := by
  subst a
  exact k.retag_site (z := fun _ => u) o fit hd sync x

end

end Crown
end OAI.NumberTheory.Langlands.LatticeModifications
