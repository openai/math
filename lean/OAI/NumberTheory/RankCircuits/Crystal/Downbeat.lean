module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Crystal.Sidelane
public import OAI.NumberTheory.RankCircuits.Crystal.Margin

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]

open Arena Tunnel
variable [PlaceAPI] [Rails]
variable {s : Slot} {l : Low s}

open Crystal.Deck Hearth Dynamo Harp
variable [z.Printer]
variable [z.Weld] [z.Airtime]
open Arena.Pt Ramp
set_option linter.unusedSectionVars false

variable (l : Low s)

abbrev poolDrum := z.onto l (z.ray (drum z.E))
abbrev poolJacket := z.onto l (z.back (jacket z.E))
abbrev poolPilot := z.onto l (z.ray (pilot z.E))

private theorem square_track {x : gS.R} {y : topS.R} (h : Tracks y x) :
    x.val ^ 2 =ₐ[gS.v] y.val ^ 2 := by
  rtrop [sq_sub_sq x.val y.val]

lemma poolPilot_sq : (z.poolPilot l).norm.val ^ 2 =ₐ[gS.v] rebate z.E := by
  have h := z.ray_sq (pilot z.E) (by brief)
  rw [pilot_entropy] at h
  unfold poolPilot rebate
  have k : (z.onto l (z.ray (pilot z.E))).norm.val ^ 2 =ₐ[gS.v]
        (z.ray (pilot z.E)).norm.val ^ 2 := by
    exact square_track (z.exposed_ray l _).norm
  rtrop

lemma drum_opposite : z.poolDrum l + z.poolJacket l = 0 := by
  rw [poolDrum,poolJacket,← (z.exposed_ray l _).onto_add (z.exposed_back l _),
    ← z.onto_zero l,
    ((z.exposed_ray l _).add (z.exposed_back l _)).eq_iff (z.exposed_zero l)]
  trop [z.ray_opposite (jacket_indep _) (jacket_complete _) (by brief) (by brief)]

variable {a b : Duet} (h : Adjacent a b)
abbrev poolReed := z.onto l (z.ray (reed z.E h))

private lemma norm_flip {x y : (z.Pool s).Pt} (opp : x + y = 0) :
    y.norm ^ 2 = x.norm ^ 2 := by
  have a := pair_superadd x y x
  have c := pair_superadd x y y
  have e := norm_add_sq x y
  rw [opp] at a c e
  rw [y.pair_comm x] at a
  simp at a c e
  cash

lemma drum_reed : 0 ≤ (z.poolDrum l).pair (z.poolReed l h) := by
  unfold poolDrum poolReed
  rtrop [(z.exposed_ray l (drum z.E)).pair (z.exposed_ray l (reed z.E h)),
    z.ray_ray_nonneg (drum z.E) (reed z.E h) (by brief) (by brief)]

variable {z} {start : z.Z.Pt} {p : Permit}

/-- Accounting at a passive start, under the local exchange before completion. -/
lemma Node.downbeat (node : z.Node p start) (fa : FreshPair p a) (fb : FreshPair p b) :
    let X := z.onto l start
    let Y := z.poolPerm s (swing z.E h) X
    Y + z.poolReed l h + z.poolJacket l = X ∧
    (z.poolPilot l).norm ^ 2 ≤ Y.pair (z.poolPilot l) := by
  have sticker := z.sticker_poolPerm l (swing z.E h)
  have swap₁ := sticker.ray (l:=l) (fun _ _ => swing_drum _ h)
  have swap₂ := sticker.ray (l:=l) (fun _ _ => swing_reed _ h)
  have e := node.exposed l
  have e' : z.Exposed l (z.permActor (swing z.E h) start) :=
    e.drive (varnish_pm ..)
  obtain ⟨pd,pb,pr,pq,cost⟩ :=
    node.percussion h (fun _ => fa.away) (fun _ => fb.away)
  have d := z.exposed_ray l (drum z.E)
  have j := z.exposed_back l (jacket z.E)
  have r := z.exposed_ray l (reed z.E h)
  have q := z.exposed_ray l (pilot z.E)
  have opp := z.drum_opposite l
  have nn := z.drum_reed l h
  dsimp only [poolDrum,poolJacket,poolReed] at opp nn
  dsimp only [poolReed,poolJacket,poolPilot]
  constructor
  · refine Margin.pivot _ swap₁ swap₂ opp (norm_flip _ opp) ?_ ?_ ?_ nn ?_
    · rtrop only [pd,e.pair d]
    · rtrop only [pb,e.pair j]
    · rtrop only [pr,e.pair r,square_track r.norm]
    · rw [← e.onto_perm]
      refine (pow_le_pow_left₀ (d_nonneg ..)
        (show _ ≤ (z.poolDrum l).d (z.poolReed l h) by
          unfold poolDrum poolReed
          rtrop only [e'.d e,d.d r,cost]) 2).trans ?_
      unfold poolDrum poolReed
      rw [d_sq]
      cash only [nn]
  · rw [← e.onto_perm]
    rtrop only [e'.pair q,square_track q.norm,pq]

lemma Node.repriseDeck (f) (node : z.Node p start)
    (fa : FreshPair p a) (fb : FreshPair p b) :
    let X := z.onto l start
    let Y := z.pulley s h f X
    Y + z.poolReed l h + z.poolJacket l = X ∧
    (z.poolPilot l).norm ^ 2 ≤ Y.pair (z.poolPilot l) := by
  let P := z.pulley s h f
  let F := z.rally s (opack fun i => flex h (clutch s.a f i))
  let M := z.poolPerm s (swing z.E h)
  let C := P * (M * F)⁻¹
  have flexS : z.Sticker F (fun i => flex h (clutch s.a f i)) := by
    unfold F
    convert z.sticker_rally l _ using 1
    funext i; standardize; rfl
  have clutterS : z.Sticker C (fun i => clutter h (clutch s.a f i)) :=
    (z.sticker_pulley l h f).mul ((z.sticker_poolPerm l _).mul flexS).inv
  have ht (i : z.k.Iris) (hp : z.Stop s i.p) : Hoists h (clutch s.a f i) :=
    motor_hoists _ (z.pool_test l hp) ..
  dsimp only
  let X := z.onto l start
  have fx : F X = X :=
    node.sticker flexS (fun _ _ => flex_keeps ..)
      (fun _ hr _ _ => flex_parallel h _ (fa.away hr))
  have cx : C X = X :=
    node.sticker clutterS (fun i hp => clutter_keeps h (ht i hp))
      (fun _ hr _ _ => clutter_parallel h _ (fa.away hr) (fb.away hr))
  have cr : C (z.poolReed l h) = z.poolReed l h :=
    clutterS.ray fun i hp => clutter_reed h (ht i hp)
  have cj : C (z.poolJacket l) = z.poolJacket l :=
    clutterS.back fun i hp => clutter_jacket h (ht i hp)
  have cp : C (z.poolPilot l) = z.poolPilot l :=
    clutterS.ray fun i hp => clutter_pilot h (ht i hp)
  have py : P X = C (M X) := by
    have : C * (M * F) = P := inv_mul_cancel_right ..
    conv_lhs => rw [← this,Arena.Obj.Iso.mul_apply,Arena.Obj.Iso.mul_apply X M F,fx]
  obtain ⟨e,w⟩ := node.downbeat l h fa fb
  change M X + _ + _ = X at e
  rw [py]
  constructor
  · rw [← cr,← cj,← C.map_add,← C.map_add,e,cx]
  · rw [← cp,C.pair,C.norm]
    exact w

end OAI.NumberTheory.RankCircuits.Archive
