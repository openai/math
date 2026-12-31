module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Tempo
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Bracket

/-!
# Applying wakes to Rees brackets

Identity arrows upstairs. No pricing conditions on the bracket bases.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ribbon

open Peak PIT Supply Wall Filter Rees Rees.Bracket
open scoped Topology Ac

variable {r : Wall.Roster} {S : Wall.Shape r} {I : Type} {B : Machine I}
  {v : Arena S B} {x y : Pod S B} {p : Duo x y v}

/-- A plain sticker on the wheel. -/
def Spool (s : Station I) (w : Qty) (q : Batch B.N) (c : ℝ) : Prop :=
  ∃ A m, ∃ (E : Battery B), q = .word A E ∧ OrdMark s w A m ∧ RoleSpare s.U A ∧
    (∀ᶠ i in s.U.f, (A i).width = w) ∧
    Tendsto (fun i => (B.bench i).rank (E i) * s.unit m i) s.U.f (𝓝 c)

variable {w : Qty} {q : Batch B.N} {c : ℝ}

lemma Spool.rise
    (u : Spool v.wheel w q c)
    (s : Swarm {v.wheel with pad := 0} w q) :
    Leaf v.st w (v.turret.parcel B q) c := by
  refine ⟨swarm_up s _ rfl, ?_⟩
  obtain ⟨A,m,E,rfl,b,spare,eq,t⟩ := u
  have k := v.turret.snd v.wheel.U
  refine ⟨A ∘ Prod.snd, m ∘ Prod.snd, fun i => E i.2, rfl, ?_, t.comp k⟩
  exact {
    white := b.white
    width := {
      supports := b.width.supports
      current := k.eventually b.width.current
      le := k.eventually b.width.le

      upper := fun l ε h => (k.eventually eq).mono fun i hi => by
        change (A i.2).width l ≤ w l + 0 + ε
        rw [hi,add_zero]
        exact le_add_of_nonneg_right h.le }
    allowed := Turret.allowed_up b.allowed
    marked := k.eventually b.marked
    gate := k.eventually b.gate
    trim := Eventually.of_forall fun _ => spare
    plain := k.eventually b.plain }

lemma aperture_tag (p : Duo x y v) (a : Bracket x y) (j : ℚ) :
    (tag p a j).yaw.1 = Sway.const _ j := by
  change Sway.const _ j + 0 + 0 = Sway.const _ j
  rw [add_zero,add_zero]

lemma fee_tag (p : Duo x y v) (a : Bracket x y) (j : ℚ) :
    (tag p a j).yaw.2 = p.left.map.yaw a.left.yaw + p.right.map.yaw a.right.yaw := by
  exact congrArg (· + _) (zero_add _)

variable {j : ℚ} {R : Rees.Crown v} {P : Rees.High v}
  {a : Bracket x y}

/-- A pose for users of the tempo. -/
lemma pose_tag (h : v.head.Live (tag p a j)) (e : a.left.width + a.right.width = w) :
    Pose v w j (tag p a j) :=
  ⟨h,(width_tag p a j).trans e,aperture_tag ..⟩

lemma Total.due {b} {h : ℚ} (ha : Open p h a)
    (live : v.head.Live (tag p a j))
    (e : a.left.width + a.right.width = w) (u : Spool v.wheel w a.box c)
    (tot : Total v R w j b) :
    len _ (R.obj (upper p a j)) = c*b :=
  tot (u.rise (e ▸ ha.closed)) (pose_tag live e)

/-- Here `MX.id` is the amplification of identity. -/
lemma Wakes.due {f g d} {h : ℚ} {l l' : Entry I x.P.Yaw} {r r' : Entry I y.P.Yaw}
    (ha : Open p h ⟨l,r,q⟩)
    (live : v.head.Live (tag p ⟨l,r,q⟩ j))
    (live' : v.head.Live (tag p ⟨l',r',q⟩ j))
    (e : l.width + r.width = w) (e' : l'.width + r'.width = w)
    (ef : p.left.map.yaw l.yaw + p.right.map.yaw r.yaw = f)
    (eg : p.left.map.yaw l'.yaw + p.right.map.yaw r'.yaw = g)
    (u : Spool v.wheel w q c)
    (wake : Wakes v P R w j f g d) :
    let a := upper p ⟨l,r,q⟩ j
    let b := upper p ⟨l',r',q⟩ j
    P.pass false a b (MX.id _ _) ∧ c*d ≤ (len _).rk (R.map a b (MX.id _ _)) :=
  wake (u.rise (e ▸ ha.closed)) (pose_tag live e) (pose_tag live' e')
    ((fee_tag ..).trans ef) ((fee_tag ..).trans eg)

end OAI.NumberTheory.Langlands.LatticeModifications.Ribbon
