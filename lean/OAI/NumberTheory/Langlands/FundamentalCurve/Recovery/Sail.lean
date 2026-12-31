module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Climate.Observe
public import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Bridge
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Stack
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Universal
import OAI.NumberTheory.Langlands.FundamentalCurve.Sample.Join
import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-!
# Universal transport criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
open Shadow Sample PrimeSpectrum Sites CategoryTheory
open Set Topology TopologicalSpace
open scoped Classical

variable {W k : Type} [CommRing k] {P : Pool W}
variable {N : Type} {m : N → Model k P}
variable {D : Stage m} {a : N} [MetricSpace (m a).R]
variable {K : Type} [Group K] [TopologicalSpace K]
variable {E : Display k}



open Record.Chart

/-- Origin of the record stack as a bridge. -/
def originBridge (D : Stage m) : Bridge D D.stack where
  obj := D.origin.data
  row := D.recordChart.step
  cart _ := IsPrest.cartesian _
  map p := by erw [base_step]; rfl
  one := by
    refine Eq.trans ?_ (gen_id D.origin (by rw [act_refl]))
    unfold step
    congr 1
    exact D.recordChart.act_refl
  mul p q := by
    unfold step
    erw [gen_comp]
    congr 1
    exact D.recordChart.act_thenPlace p q
  chart := {
    reaches a := ⟨toChart a⟩
    connected f g := .trans _ _ _ (.symm _ _ (connected f)) (connected g) }

namespace Climate

variable (c : Climate D a K)

abbrev song : c.Sky → PrimeSpectrum D.Chart := comap c.view

@[fun_prop] theorem song_cont : Continuous c.song := continuous_comap _

theorem song_dense : DenseRange c.song := dense_spec _ c.view_inj

theorem loc_song (b : Bridge D E) (p x) :
    locMap (b.row p) (c.song x) = c.song (c.fog p x) := by
  change comap (coeff (baseMap (b.row p))).toRingHom (c.song x) = _
  rw [b.map]
  rfl

theorem song_orb (g x) : c.song (c.orb g x) = c.song x := by
  ext
  simp [song,orb,spin_view]


/-- Band comparison data. A marking factorization condition plus
a gauge living on the vault with observable ratios. -/
structure Sail (b : Bridge D E) {L : Type} [Group L] [TopologicalSpace L]
    (T : TransLaw E L) where
  pi : K →ₜ* L
  onto : Function.Surjective pi
  factor {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MetrizableSpace G] (φ : K →ₜ* G) : (∀ g, c.Retained g → φ g = 1) →
      ∃ ψ : L →ₜ* G, ∀ g, ψ (pi g) = φ g
  y : Finset P.I
  u : c.Sky → L
  on_y : c.On y u
  orb (g x) : u (c.orb g x) = u x * (pi g)⁻¹
  gauge (p x) : T.trans (b.row p) (c.song x) = u x * (u (c.fog p x))⁻¹
  mixed (p q : D.Rows) : Disjoint (y.map p.emb) (y.map q.emb) →
    ∃ z : C(PrimeSpectrum (D.word (y.map p.emb ∪ y.map q.emb)), L), ∀ x,
      z (comap (D.word _).val.toRingHom (c.song x)) =
        u (c.fog p x) * (u (c.fog q x))⁻¹

/-- API for the abstract splitting theorem. -/
structure Splits : Prop where
  universal {F : Display k} [IsSite F] (b : Bridge D F)
    {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [MetrizableSpace L] [CompactSpace L] (T : TransLaw F L) :
    c.Sail b T → Universal T


def barren [Subsingleton K] (b : Bridge D E) :
    c.Sail b (.trivial E Unit) where
  pi := 1
  onto z := ⟨1,rfl⟩
  factor φ _ := ⟨1,fun g => by rw [Subsingleton.elim g 1,map_one φ]; rfl⟩
  y := ∅
  u _ := 1
  on_y := ⟨fun _ => 1,continuous_const,fun _ => rfl⟩
  orb _ _ := rfl
  gauge _ _ := rfl
  mixed _ _ _ := ⟨.const _ 1,fun _ => rfl⟩

theorem Splits.simple {c : Climate D a K} [Subsingleton K] [IsSite E]
    (h : c.Splits) (b : Bridge D E) : SimpleSite E := by
  have u := h.universal b _ (c.barren b)
  refine ⟨?_,?_⟩
  · intro M _ _ s ns
    obtain ⟨m,⟨_,e⟩,r⟩ := u.fixed (.trivial Unit M) ⟨s,ns⟩
    exact ⟨m,e,fun n j => r n ⟨fun _ => rfl,j⟩⟩
  · intro G _ _ _ _ P
    obtain ⟨ψ,⟨v⟩⟩ := u.versal P
    refine ⟨v.val,fun f => (v.natural f).trans ?_⟩
    refine Eq.trans ?_ (P.act_one _)
    congr 1
    ext
    exact map_one ψ

variable {M : Type} [TopologicalSpace M] [T2Space M]

theorem steady {f : c.Sky → M} (hf : Continuous f)
    (h : ∀ p x, f (c.fog p x) = f x) (x y) : f x = f y := by
  obtain ⟨p,q,d⟩ := D.disjoint_columns
  have dn : DenseRange (fun z => (c.fog p z,c.fog q z)) := by
    refine pair_dense _ _ (fun u v hu hv => ?_)
    obtain ⟨s,a⟩ := c.pal_cover u
    obtain ⟨t,b⟩ := c.pal_cover v
    refine indep ?_ ⟨_,c.push_pal p a⟩ ⟨_,c.push_pal q b⟩ (fun e => hu ?_) (fun e => hv ?_)
    · rw [Finset.disjoint_left]
      simp only [Finset.mem_map]
      rintro _ ⟨i,_,rfl⟩ ⟨j,_,e⟩
      exact d i j e.symm
    · exact (c.push_isometry p).injective ((congrArg Subtype.val e).trans (map_zero _).symm)
    · exact (c.push_isometry q).injective ((congrArg Subtype.val e).trans (map_zero _).symm)
  show f (x,y).1 = f (x,y).2
  exact dn.induction_on (x,y)
    (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd))
    (fun z => (h p z).trans (h q z).symm)

variable {c} {b : Bridge D E} [Nontrivial c.vault]
variable {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
variable {T : TransLaw E L}


theorem Sail.fixed (d : c.Sail b T) (A : ActOn L M) (s : T.Section A) :
    ∃! m, (∀ g, A.ap g m = m) ∧ (∀ X x, s.val X x = m) := by
  let f x := A.ap (d.u x)⁻¹ (s.val b.X (c.song x))
  have hf : Continuous f := A.continuous.comp (d.on_y.cont.inv.prodMk
    ((s.val b.X).continuous.comp c.song_cont))
  let y : c.Sky := Classical.ofNonempty
  have e (x) : f x = f y := by
    refine c.steady hf (fun p z => ?_) x y
    dsimp [f]
    rw [← s.natural (b.row p) (c.song z), d.gauge, A.ap_mul, A.inv_ap_ap,
      c.loc_song]
  have fix (g) : A.ap g (f y) = f y := by
    obtain ⟨g,rfl⟩ := d.onto g
    simpa [f,d.orb,c.song_orb] using e (c.orb g y)
  have play (x) : s.val b.X x = f y := by
    refine c.song_dense.induction_on x (isClosed_eq (s.val _).continuous continuous_const)
      (fun z => ?_)
    calc
      _ = A.ap (d.u z) (f z) := (A.ap_inv_ap ..).symm
      _ = _ := by rw [e z,fix]
  refine ⟨f y,⟨fix,fun X x => ?_⟩,fun n hn => (hn.2 _ _).symm.trans (play (c.song y))⟩
  rw [← s.natural (b.chart.reaches X).some x, play, fix]

end Climate

/-- API quantifying all inputs for split universal transport. -/
def HaveSplitting : Prop :=

  ∀ {W k : Type} [CommRing k] {P : Pool W}
    {N : Type} {m : N → Model k P}
    {D : Stage m} {a : N} [MetricSpace (m a).R]
    [Nontrivial (m a).R] [IsTopologicalRing (m a).R] [Debit (m a).R]
    {K : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (c : Climate D a K), D.CanClose → c.Ready → c.Splits

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery
