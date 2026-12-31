module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Spar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Trials
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Permit.Tie
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.SuffixEff

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


lemma away_rest {n} (i : restIdx n) : Band.Away (Rest.r n i) := by
  let v := Rest.r n i
  intro hv
  change Fin.tail v = ⊥ at hv
  have e : front (v 0) ⊥ = v := by rw [← hv,front,Fin.cons_self_tail]
  rw [front_eq] at e
  rcases h : v 0 with _|_ <;> rw [h] at e
  · exact (restEquiv n i).property.1 e.symm
  · exact (restEquiv n i).property.2 e.symm

open Program Trials Test

namespace Spar

variable {p : e.Packet} {l : Launch M D} {d : D}
   (s : Spar p l d)
   {flat : Prop} {a : Crew M D} (w : a.Sound e flat)
   (b : Trial e a)

open scoped Ac

lemma certified_at (h : b.x.has p) (j : b.x.fits l.all)
    (g : ∀ v, Band.Away v → b.x.dom e.head (s.box.obj v))
    (late : b.r.Late e d (e.head.lab (b.x.tag p)) l)
    (i : ℤ) (hi : 0 < i) :
    (page w b).reads (rest s.box) (-i) := by
  let y := b.x.add h
  have u : ∀ v, Band.Away v → y.dom e.head (s.band.obj v) :=
    fun v r => b.x.dom_add h (s.compat v)
      (j.mono (.of_forall (use_all l (Fin.tail v)))) (g v r)
  have eq : y.pre.tag = b.x.tag p := congrArg (· + _) (Context.tag _).symm
  have k := late y.toContext y.ok (b.x.fits_add h j s.fresh) (congrArg _ eq)
    (fun v r => (u v r).2)

  let P := (audit w b).toPermit
  let D := FullDom (@Band.Away l.n)
  let v := Rest.r l.n
  let V i : D := ⟨v i,away_rest i⟩
  let f (i j) (t : Edge i j) :=
    b.r.raw e y.toContext (s.band.obj i) (s.band.obj j) ((l.band d).map t.le)
  let Y i := b.r.see e y.toContext (s.band.obj i)
  obtain ⟨z⟩ := P.tie b.x h (FullDom.inc Band.Away ⋙ s.band)
    (fun i => s.compat i.val)
    (fun i => u i.val i.ok)
    (fun i => g i.val i.ok)
  suffices AwayEdges (page w b) s.box (fun i => g _ (away_rest i)) Y f
      (fun i => z.symm.app (V i)) from this.reads k i hi
  intro i j t
  have e0 := (P.proper y).arrow (u _ (away_rest i)) (u _ (away_rest j))
    ((band_runs s.basic s.eff s.lic).go t.le)
  dsimp only [f]
  rw [← e0]
  exact z.inv.naturality (show V i ⟶ V j from Cube.hom t.le)


open Filter
open scoped Topology

lemma certified (q : Word e)
    (g : ∀ v, Band.Away v → Beyond q (s.box.obj v))
    (late : ∀ᶠ y in 𝓝 (e.head.lab p.val.tag - e.head.lab q.tag),
      ∀ r, a r → Reader.Late r e d y l)
    (i : ℤ) (hi : 0 < i) :
    Cert w q (rest s.box) (-i) := by
  have u : Tendsto (fun b => e.head.lab (b.x.tag p)) (tests w q)
      (𝓝 (e.head.lab p.val.tag - e.head.lab q.tag)) :=
    tendsto_pi_nhds.mpr fun j =>
      Rat.isUniformEmbedding_coe_real.isEmbedding.tendsto_nhds_iff.mpr
        ((tendsto_pi_nhds.mp (location w q p)) j)
  have k : ∀ᶠ b in tests w q, ∀ v, Band.Away v → b.x.dom e.head (s.box.obj v) :=
    eventually_all.mpr fun v => eventually_all.mpr fun hv => domain w q (g v hv)
  unfold Cert
  filter_upwards [has w q p,fits w q s.lic.usage,k,u.eventually late]
    with b h j g late
  exact s.certified_at w b h j g (late _ b.valid) i hi

end Spar

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
