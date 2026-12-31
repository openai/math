module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lamps.Show.LampsReady
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.LampDetect
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ShellAny
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ZoomLimit

/-! # Simultaneous sales -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lamps
open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

variable {K : Registry H r}

variable {ξ ε : ℝ} {L : Lamps K P Z ξ}
    {cr : Y.Crest ct} {b e : ℝ} (A : L.Show W cr b)
    {w : Vec d ℝ} {T : K.ribbon.I → Stock.Detect F.K d}

lemma Show.spaced (ε) (w) :
    ∃ E, L.stock.Spaced w ε (W.outlet cr s₀ Z (price H.line)) A.seat E := by
  have h : ∀ᶠ s in 𝓝[>] 0, ∀ i n, (L.c i).deck.Has n →
      W.near s ((A.cast i).p.site 0) (A.seat i n) := by
    refine eventually_all.mpr fun i => ?_
    let a := A.cast i
    obtain ⟨u,u0,hi,v⟩ := a.shines.dial_small a.still
    have : ∀ᶠ s in 𝓝[>] 0, u ≤ Real.exp (-s) :=
      continuous_neg.rexp.continuousWithinAt (le_mem_nhds (by simpa))
    filter_upwards [this,self_mem_nhdsWithin] with s us pos n hn
    exact a.polar.foot (a.good hn).1 pos (fun i =>
      (v _ n hn i).trans ((mul_le_of_le_one_left (by positivity)
        (Lantern.finger a.τ i : unitBall F.K).property).trans us))

  classical
  obtain ⟨s,h,pos⟩ := (h.and self_mem_nhdsWithin).exists
  exact ⟨⟨Finset.univ.image K.ticket,
          Finset.univ.image (fun i => (A.cast i).p.site 0),s,pos,_⟩,
    fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i),
    fun i n hn => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), h i n hn.1⟩,le_rfl⟩

@[expose] def Show.Agrees
    {C' : Scene S F} {X' : Type} [MulAction R.JAll X'] {W' : World C' σ X'}
    {ct' : Y.Activation r C'} {cr' : Y.Crest ct'}
    (e : ℝ) (A : L.Show W cr b) (A' : L.Show W' cr' b) : Prop :=
  ∀ i n m, (L.c i).deck.Has n → (L.c i).deck.Has m →
    W.near e (A.seat i n) (A.seat i m) →
      W'.near e (A'.seat i n) (A'.seat i m)


theorem Show.sales [Soundness R] [ShellLaw]
    (L : Lamps K P Z ξ)
    (atr : Atrium H) (rings : Rings r H.line)
    (px : 0 < ξ) (pe : 0 < ε) (pb : 0 < b) (vb : VG F.K b) :
    ∃ e, b < e ∧ VG F.K e ∧
      ∀ {C : Scene S F} {X : Type} [MulAction R.JAll X] {W : World C σ X}
        {ct : Y.Activation r C} {cr : Y.Crest ct}
        (A : L.Show W cr b), ∃ E,
      ∀ᶠ j in 𝓝[>] 0,
        (W.outlet cr s₀ Z (price H.line)).Market E K.tolls d ξ ε b e j ∧
        ∀ {C' : Scene S F} {X' : Type} [MulAction R.JAll X'] {W' : World C' σ X'}
          {ct' : Y.Activation r C'} {cr' : Y.Crest ct'}
          (A' : L.Show W' cr' b),
          Show.Agrees e A A' →
            ∃ E', (W'.outlet cr' s₀ Z (price H.line)).Market E' K.tolls d ξ ε b e j := by
  obtain ⟨r,pr,sup⟩ := ShellLaw.all F d pe
  have fresh : L.stock.Fresh Shell.Curve K.tolls ε r :=
    ⟨K.proper.pos,fun h _ => h.1 _,fun h => ((L.cost _).trans h.2.symm).le,
     fun i => sup _ (L.shines i).good⟩
  obtain ⟨w,hw,vw,sold⟩ := Stock.sold fresh pe px (VG.pi_dense F.K _)
    _ L.op L.ne (fun i => (L.shell i).symm.subset)
  obtain ⟨e,ve,gap,-⟩ := VG.between F.K (lt_add_one (r*b))
  have le := (lt_mul_of_one_lt_left pb pr).trans gap
  refine ⟨e,le,ve,?_⟩
  intro C X _ W ct cr A
  choose T works rt gap dep close using fun i =>
    (A.cast i).detect pr gap vb ve w

  have runs : L.stock.Runs w b e T r := ⟨works,gap,rt,dep⟩
  have c : A.Consonant w e T :=
    fun i x y h g => (close i x y h g).mp
  obtain ⟨E,h⟩ := A.spaced ε w
  refine ⟨E,?_⟩
  filter_upwards [sold b e T] with j sold
  refine ⟨sold runs _ _ (A.ready atr rings hw vw le.le px c) E h,?_⟩
  intro _ _ _ _ _ _ A' match'
  have c' : A'.Consonant w e T :=
    fun i x y h g k => match' i x y h.1 g.1 (c i x y h g k)
  obtain ⟨E,h⟩ := A'.spaced ε w
  exact ⟨E,sold runs _ _ (A'.ready atr rings hw vw le.le px c') E h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Lamps
