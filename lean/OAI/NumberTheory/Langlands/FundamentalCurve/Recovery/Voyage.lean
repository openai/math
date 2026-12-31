module

import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack.Fleet
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Sail
import Mathlib.Tactic.Group

/-!
# The abstract splitting theorem

Now pair gauges for arbitrary torsor and phase. The marking factors by
phase group since it kills retained elements. This gives the expected vault
reading of the isomorphism of torsors (joint). The synchronization condition
is automatic: both gauge ratios are observable between two disjoint frames,
so in the comparison for Lock the fluctuations of the joint reading are
conjugate in a fixed compact group action. Extend by Fleet; thus present the
arbitrary torsor. The other clause (fixed points) was already done in Sail.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Rack
open Sites CategoryTheory Shadow Ajar
open PrimeSpectrum TopologicalSpace Set
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W} {N : Type} {m : N → Model k P}
variable {D : Stage m} {E : Display k} {b : Bridge D E}

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {Q : Torsor E G} {I : Type} [Fintype I]
variable {R S T : Rack Q b.X I}

variable [IsSite E]
variable {a : N} [MetricSpace (m a).R] {K : Type} [Group K] [TopologicalSpace K]
variable {c : Climate D a K}

open Climate Sample Topology
open Filter hiding comap map

theorem rest {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    {f : X → Y} {S} (h : ContinuousOn f S)
    {x y} (k : x ⤳ y) (a : x ∈ S) (b : y ∈ S) : f x = f y :=
  (((subtype_specializes_iff (⟨x,a⟩ : S) ⟨y,b⟩).mpr k).map h.domRestrict).eq

variable {L : Type} [Group L] [TopologicalSpace L]
variable {J : TransLaw E L}
variable (d : R.Gauge c) (s : c.Sail b J) (ψ : L →ₜ* G)

theorem narrow [CompactSpace L] {U} (h : U ∈ 𝓝 (1 : G)) :
    ∃ V ∈ 𝓝 (1 : G), ∀ x ∈ V, ∀ l, ψ l * x * (ψ l)⁻¹ ∈ U := by
  have C : Continuous (fun p : L × G => ψ p.1 * p.2 * (ψ p.1)⁻¹) := by fun_prop
  obtain ⟨_,V,_,o,m,v,t⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (1:G))) ((isOpen_interior (s := U)).preimage C) (by
      rintro ⟨l,x⟩ ⟨_,(rfl : x = 1)⟩
      simpa using mem_interior_iff_mem_nhds.mpr h)
  exact ⟨V,o.mem_nhds (v rfl),fun x a l => interior_subset (t (a := (l,x)) ⟨m trivial,a⟩)⟩

abbrev stretch := d.y ∪ s.y
abbrev weave : R.Sound c (stretch d s) := d.sound.mono Finset.subset_union_left

def joint (p i z) := d.row p i z * (ψ (s.u (c.fog p z)))⁻¹

variable [MetrizableSpace G] [MetrizableSpace L]

theorem shift (p i q j)
    (g : Disjoint (spot p (stretch d s)) (spot q (stretch d s)))
    {z z'} (m : (weave d s).Meet p i q j z z') :
    ∃ l, (joint d s ψ p i z)⁻¹ * joint d s ψ p i z' =
      ψ l * ((joint d s ψ q j z)⁻¹ * joint d s ψ q j z') * (ψ l)⁻¹ := by
  obtain ⟨x,a,b,e,e'⟩ := m
  have t := (weave d s).cross p q g
  have sub (p : D.Rows) : spot p s.y ⊆ spot p (stretch d s) :=
    spot_mono p Finset.subset_union_right
  obtain ⟨l,read⟩ := s.mixed p q (g.mono (sub p) (sub q))
  let phase := l ∘ comap (Subalgebra.inclusion
    (D.word_mono (Finset.union_subset_union (sub p) (sub q)))).toRingHom
  have line (w) (h : proj _ (c.song w) ⤳ x) :
      joint d s ψ p i w = t.run i j x * joint d s ψ q j w * (ψ (phase x))⁻¹ := by
    have e : phase x = s.u (c.fog p w) * (s.u (c.fog q w))⁻¹ :=
      ((h.map (show Continuous phase from l.continuous.comp (continuous_comap _))).eq).symm.trans
        (read w)
    have u := d.sound.mem p i w
    have v := d.sound.mem q j w
    rw [e,map_mul,map_inv,← rest (t.cont i j) h ⟨u,v⟩ ⟨a,b⟩, t.reads i j u v,
      ← murmur,d.split]
    unfold joint Gauge.row; group
  exact ⟨phase x, by rw [line z e,line z' e']; group⟩

variable [CompactSpace L]

/-- Paired gauge difference. -/
def flotilla (match_ : ∀ g, ψ (s.pi g) = d.mark g) :
    Fleet R c (stretch d s) where
  s := weave d s
  val := joint d s ψ
  on p i := ((((d.on i).mono Finset.subset_union_left).pair
    (s.on_y.mono Finset.subset_union_right)).post
      (continuous_fst.mul (ψ.continuous.comp continuous_snd).inv)).fog p
  orb p i g z := by
    unfold joint Gauge.row
    rw [fog_orb,d.orb,s.orb,map_mul,map_inv,match_]
    group
  lock U h := by
    obtain ⟨V,v,n⟩ := narrow ψ h
    refine ⟨_,v,fun p i q j z z' g m => ?_⟩
    obtain ⟨l,e⟩ := shift d s ψ p i q j g m
    rw [e]
    exact ⟨fun k => by simpa [mul_assoc] using n _ k l⁻¹,fun k => n _ k l⟩

variable [Nontrivial c.vault] [IsTopologicalRing (m a).R] [Debit (m a).R]

include d s in
theorem present_push (ready : c.Ready) :
    ∃ ψ : L →ₜ* G, Nonempty (Q.Frame (J.push ψ)) := by
  obtain ⟨ψ,e⟩ := s.factor d.mark d.retains
  choose v h r using (flotilla d s ψ e).extend ready 1
  rw [move_one] at h
  change ∀ i z, v i (c.song z) = d.u i (c.fog 1 z) * (ψ (s.u (c.fog 1 z)))⁻¹ at r
  simp only [fog_one] at r
  have split := d.split 1
  unfold murmur at split
  rw [move_one] at split
  simp only [fog_one] at split
  refine ⟨ψ,R.present_from b.chart _ v h (fun i j => ?_) (fun p i j => ?_)⟩
  · intro x a t
    refine dense_eq c.song_dense ((openDoor _).inter (openDoor _))
      (((R i).cont (R j)).mul ((h j).mono inter_subset_right))
      ((h i).mono inter_subset_left) (fun z _ => ?_) (x := x) ⟨a,t⟩
    have m := split i 1 j z
    rw [move_one,fog_one] at m
    rw [Pi.mul_apply,r,r,m]; group
  · intro x a t
    let w := (J.push ψ).trans (b.row p)
    refine dense_eq c.song_dense ((openDoor _).inter (openDoor _))
      (((R i).cont (R.move p j)).mul ((h j).comp (locMap (b.row p)).continuous.continuousOn
        (fun _ q => q.2)))
      (((h i).mono inter_subset_left).mul w.continuous.continuousOn) (fun z _ => ?_)
      (x := x) ⟨a,t⟩
    have W : w (c.song z) = ψ (s.u z) * (ψ (s.u (c.fog p z)))⁻¹ := by
      rw [← map_inv,← map_mul,← s.gauge]; rfl
    rw [Pi.mul_apply,Function.comp_apply,Pi.mul_apply,loc_song,W,r,r,split]; group

end Rack

public theorem HaveSplitting.proved : HaveSplitting := by
  intro W k _ P N m D a _ _ _ _ K _ _ _ c close ready
  constructor
  intro F _ b L _ _ _ _ _ J s
  refine ⟨s.fixed, ?_⟩
  intro G _ _ _ _ Q
  obtain ⟨I,_,R,⟨d⟩⟩ := Rack.gauge ready close b Q
  exact Rack.present_push d s ready

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
