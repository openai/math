module
-- OAI.NumberTheory.EllipticRank changes: sparse contracts.
public import OAI.NumberTheory.RankCircuits.Crystal.Rotor
public import OAI.NumberTheory.RankCircuits.Crystal.Clef

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive) [z.Ukulele]

open Arena Tunnel Crystal.Deck Hearth Dynamo Harp Stencil Crystal.Port

variable {a b : Duet}

private lemma ping_as_note (m : Rod z.E) (q i) :
    z.ping (probeLine m (basicPick z.E i)) q =
      tuning ((2*q)⁻¹) • z.harp.note (probeNote m i) := by
  simp [ping,harp_note,noteLine_probe]

lemma onBeat_of_note {X Y : z.Z.Pt} {m : Rod z.E}
    (h : ∀ i τ, ifst i = up m τ → z.harp.note i Y = z.harp.note i X) :
    z.OnBeat X Y m := by
  intro q g
  have e : up m 0 = m := by standardize; simp
  have leash : z.leash m Y = z.leash m X := by
    rw [leash_apply,leash_apply]
    congr 1
    funext i
    exact h _ 0 (by rw [e]; standardize; rfl)
  have taps (m') (τ) (e : up m τ = m') (q i) : z.tap m' q i Y = z.tap m' q i X := by
    subst m'
    rw [tap,peep,Loss.rsum_apply (by legal),Loss.rsum_apply (by legal)]
    congr 1
    funext r
    rw [chirp]
    split
    · rw [ping_as_note,Loss.smul_apply,Loss.smul_apply,h _ (τ+hval r) (by
        rw [← smul_up]; standardize; rfl)]
    · simp
  exact ⟨⟨g.fine,by rw [leash]; exact g.leash,fun i => by rw [taps _ _ e]; exact g.taps i⟩,
    by rw [toot,toot,taps _ _ rfl]⟩

lemma switcher_onBeat (h : Adjacent a b) (X : z.Z.Pt) (w k) :
    z.OnBeat X (z.permActor (switcher z.E b) X) (ribbon z.E a w k) := by
  refine z.onBeat_of_note (fun i τ e => z.note_transport i i _ (z.k.audition_pm _) rfl ?_ X)
  have p (m) (f : GridM z.E ⟶ᵢ z.k.K) : ∃ v, pluck (up m τ) f = pluck m v := by
    standardize
    exact ⟨fun x => f (z.E.ℓ ^ τ • x),rfl⟩
  rw [noteLine,e,(p _ _).choose_spec,switcher_patch h]

variable [z.Printer] [z.Weld] {z}

lemma Node.switcher_mellow {p X} (n : z.Node p X) (fresh : FreshPair p b) :
    z.Mellow (switchColor z.E b) (z.permActor (switcher z.E b) X) := by
  refine n.mellow_perm _ _ (fun r hr => switcher_parallel (fun j e => fresh j (e ▸ hr))) ?_
  intro s hs x
  obtain ⟨t,o⟩ := switcher_obs hs x
  rw [seedCast_apply,seedCast_apply,t]
  congr 1
  standardize with o
  exact congrArg Prod.snd o

variable [PlaceAPI] [Rails] [z.Airtime] {s : Slot}

lemma Node.backBeat (l : Low s) {p X} (n : z.Node p X)
    (h : Adjacent a b) (fresh : FreshPair p b) {w i j y r t u}
    (breeze : z.Breezy (switchColor z.E b) (ribbon z.E a w i) (ribbon z.E a w j) y r t
      (u * (z.poolPerm s (switcher z.E b))⁻¹)) :
    z.BackBeat l X (u (z.onto l X)) (ribbon z.E a w i) (ribbon z.E a w j) y r t := by
  have x := n.exposed l
  refine ⟨_,_,_,_,?_,?_,n.switcher_mellow fresh,
    z.switcher_onBeat h _ _ _,z.switcher_onBeat h _ _ _, breeze,?_⟩
  · exact x.drive (varnish_pm ..)
  · exact (Arena.Obj.Iso.box ..).mpr n.railed
  · rw [x.onto_perm,Arena.Obj.Iso.mul_apply,Arena.Obj.Iso.inv_apply_apply]

end OAI.NumberTheory.RankCircuits.Archive
