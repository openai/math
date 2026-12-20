module
-- OAI.NumberTheory.EllipticRank changes: RMS recodings.
public import OAI.NumberTheory.RankCircuits.Lantern.Reecho
public import OAI.NumberTheory.RankCircuits.Lantern.Codon
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass
public import OAI.NumberTheory.RankCircuits.Crystal.Cymbal

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]

open Crystal.Deck Tunnel Hearth Ramp Arena.Pt Leaf
set_option linter.unusedSectionVars false
variable [z.Printer] [z.Weld]

variable {I J : NSA.Obj.{0}} {X : Packet z.E ⟶ᵢ I} {Y : Packet z.E ⟶ᵢ J}

variable [z.PrinterOK]

lemma permActor_ray {f} (h : Swaps f X Y)
    (x : ThinArrow X) (y : ThinArrow Y) :
    (z.permActor f (z.ray X)).Near pressS (z.ray Y) := by
  apply z.near_perm
  intro t r d
  obtain ⟨p,tp,s,e⟩ := h t r
  have a (w) := e (satActor t r d w) (tile_satActor ..) (row_satActor ..)
  simp only [rayCast_apply,a,seen_satActor]
  exact z.songbook.ray s (tp.mono z.songbook.includes) x y

lemma permActor_back {f} (h : Swaps f X Y)
    (x : ThinArrow X) (y : ThinArrow Y) :
    (z.permActor f (z.back X)).Near pressS (z.back Y) := by
  apply z.near_perm
  intro t r d
  obtain ⟨p,tp,s,e⟩ := h t r
  have a (w) := e (satActor t r d w) (tile_satActor ..) (row_satActor ..)
  simp only [backCast_apply,a,seen_satActor]
  exact z.songbook.back s (tp.mono z.songbook.includes) x y

lemma permActor_mt {f} (h : KeepsMT f) :
    (z.permActor f z.mt).Near pressS z.mt := by
  apply z.near_perm
  intro t r d
  obtain ⟨p,tp,s,e⟩ := h.2 t r
  have a (w) := e (satActor t r d w) (tile_satActor ..) (row_satActor ..)
  simp only [mtCast_apply,h.1,tile_satActor,a,seen_satActor]
  exact z.songbook.mt t s (tp.mono z.songbook.includes)

lemma permActor_seed {f} (h : Keeps f) :
    (z.permActor f z.seed).Near pressS z.seed := by
  rw [z.seed_eq,Arena.Obj.Iso.map_add]
  exact (z.permActor_mt h.1).add (z.permActor_ray h.2 (by brief) (by brief))

variable {a b : Duet} (h : Adjacent a b)

lemma swing_cost :
    ((z.permActor (swing z.E h) z.seed).d z.seed).val ≤ₐ[pressS.v]
      ((z.ray (drum z.E)).d (z.ray (reed z.E h))).val := by
  let f := z.permActor (swing z.E h)
  let c := z.ray (core z.E h)
  let d := z.ray (drum z.E)
  let r := z.ray (reed z.E h)
  have n : z.seed.Near pressS (z.mt + (c + r)) := by
    have w := z.ray_joint (core_reed _ h) (by brief) (by brief)
    rw [z.ray_congr (core_same _ h)] at w
    rw [z.seed_eq]
    exact (Near.refl _).add w
  have m : (f z.seed).Near pressS (z.mt + (c + d)) := by
    refine (n.iso f).trans ?_
    rw [Arena.Obj.Iso.map_add,Arena.Obj.Iso.map_add]
    exact (z.permActor_mt (swing_keepsMT _ h)).add
      ((z.permActor_ray (swing_core _ h) (by brief) (by brief)).add
       (z.permActor_ray (swing_reed _ h) (by brief) (by brief)))
  have damper (t x y : z.Z.Pt) : (t+x).d (t+y) ≤ x.d y := by simpa using t.d_add t x y
  change ((f z.seed).d z.seed).val ≤ₐ[pressS.v] (d.d r).val
  rtrop only [m.d n,damper z.mt (c+d) (c+r), damper c d r]

variable {z} {p : Permit} {x : z.Z.Pt}

private lemma hears {R : Packet z.E ⟶ᵢ I} (g : z.Node p x)
    (s : ∀ k, k ∈ p.rows → Stows k R) (m : hFactors R (letterbook z.E)) (t : ThinArrow R) :
    (z.ray R).norm.val^2 ≤ₐ[pressS.v] (x.pair (z.ray R)).val := by
  rtrop only [z.ray_sq R t,z.seed_ray m t,g.pair_ray s]

lemma Node.percussion (g : z.Node p x)
    (u : ∀ k, k ∈ p.rows → Away a k) (v : ∀ k, k ∈ p.rows → Away b k) :
    let d := z.ray (drum z.E)
    let j := z.back (jacket z.E)
    let r := z.ray (reed z.E h)
    let q := z.ray (pilot z.E)
    let y := z.permActor (swing z.E h) x
    0 ≤ₐ[pressS.v] (x.pair d).val ∧
    0 ≤ₐ[pressS.v] (x.pair j).val ∧
    r.norm.val^2 ≤ₐ[pressS.v] (x.pair r).val ∧
    q.norm.val^2 ≤ₐ[pressS.v] (y.pair q).val ∧
    (y.d x).val ≤ₐ[pressS.v] (d.d r).val := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_⟩
  · rtrop only [z.seed_ray_nonneg (drum z.E) (by brief),
      g.pair_ray (fun _ _ => drum_stow z.E _)]
  · rtrop only [z.seed_back_nonneg (jacket_codon _) (jacket_letters _) (by brief),
      g.pair_back (fun _ _ => jacket_stow z.E _)]
  · exact hears g (fun _ k => reed_stow _ _ (u _ k)) (reed_letters ..) (by brief)
  · let f := z.permActor (swing z.E h)
    let q := z.ray (pilot z.E)
    let w := z.ray (flaglet z.E h)
    change q.norm.val^2 ≤ₐ[pressS.v] ((f x).pair q).val
    have e : (f w).Near pressS q :=
      z.permActor_ray (swing_flaglet _ h) (by brief) (by brief)
    have m : pressS.Mod (f w).norm.val := by
      rw [Arena.Obj.Iso.norm]; unfold w
      rtrop [(z.box_ray (flaglet z.E h)).norm_sq,z.mass_Z]
    have n : pressS.Mod (f x).norm.val := by
      rw [Arena.Obj.Iso.norm]; rtrop [g.visored.norm_sq,z.mass_Z]
    have s : (f w).norm.val^2 ≤ₐ[pressS.v] ((f x).pair (f w)).val := by
      rw [Arena.Obj.Iso.norm,Arena.Obj.Iso.pair]
      exact hears g (fun _ k => flaglet_stow _ _ (u _ k)) (flaglet_letters ..) (by brief)
    rtrop only [s,e.norm_sq m,(Near.refl _).pair e n m]
  · have cost := g.d_parallel
      (fun _ k => swing_parallel (E:=z.E) h (u _ k) (v _ k))
    rw [d_comm, d_comm z.seed] at cost
    rtrop only [cost,z.swing_cost h]

end OAI.NumberTheory.RankCircuits.Archive
