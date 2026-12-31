module

public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Power
public import OAI.NumberTheory.Langlands.LatticeModifications.Support.Chalet
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-!
# Passing from Hot to support; geometric boot
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Support

open Langlands
open Langlands.AG Higher Space _root_.CategoryTheory _root_.Topology
open scoped RatTopology

variable {k : Type} [Field k] {X Y Z W T : Space k}

open Gr
variable {A G : Space k} [Gr A] [Gr G]

variable (p : ℕ) [Fact p.Prime] [CharP k p] [IsAlgClosed k]
variable [BM (Space k)] [Fog k]
variable [Helper p k]
open Relay

variable {F : Fuel k} {s : Set X.BasePts} {t : Set Y.BasePts}
variable {m i : ℤ}

section
omit [CharP k p] [IsAlgClosed k] [Helper p k]

lemma Hot.pull [Good X] [Good Y] (c : IsLocallyClosed s) (d : IsLocallyClosed t)
    {f : X.BasePts → Y.BasePts}
    (p : Pol s f) (bij : Set.BijOn f s t)
    (reflect : ∀ g, Set.MapsTo g t s →
      Pol t (fun y => f (g y)) → Pol t g)
    (hot : Hot F t m i) : Hot F s m i := by
  rcases s.eq_empty_or_nonempty with e | h
  · rw [e]; exact Hot.empty ..
  have : Nonempty X.BasePts := ⟨h.choose⟩
  let g := Function.invFunOn f s
  have q : Pol t g := reflect _ bij.surjOn.mapsTo_invFunOn ((Pol.self _).congr fun _ h => bij.invOn_invFunOn.2 h)
  exact hot.transfer d c q p bij.surjOn.mapsTo_invFunOn bij.mapsTo
    bij.invOn_invFunOn.2 bij.invOn_invFunOn.1

end

include p in
omit [BM (Space k)] [Fog k] in
lemma Pol.of_closed {j : Y ⟶ Z} (h : ClosedImm j)
    {f : X.BasePts → Y.BasePts}
    (r : Pol s (fun x => ptFn j (f x))) : Pol s f := by
  constructor
  intro D hd a w
  obtain ⟨b, e⟩ := r.eval hd a w
  obtain ⟨c, rfl⟩ := Helper.reflect p b hd h (fun x => ⟨_, (e x).symm⟩)
  have := h.mono
  exact ⟨c, fun x => app_injective j (e x)⟩

omit [BM (Space k)] [Fog k] [Helper p k] in
lemma high_map (j : X ⟶ Y) (x) :
    up p (ptFn j x) = ptFn (j.perfection p) (up p x) := by
  apply (down_bij p).1
  rw [low]
  change _ = ptFn (j.perfection p ≫ perfection.proj p _) (up p x)
  rw [Hom.perfection_proj]
  exact (congrArg (ptFn j) (low p x)).symm

lemma pq_good (X : Space k) [QP X] : Good (X.perfection p) :=
  Fog.probe (Helper.pq X)

variable {p}

lemma pair_apply [Good Y] {z₀ z : Set Y.Pt} (P : Pair p Y z₀ z)
    (hz : IsLocallyClosed (tr z \ tr z₀)) (h : Hot F (tr z \ tr z₀) m i)
    (t : ℕ) (ht : i + t < m) :
    F.book.Equi P.incl i t := by
  have := P.qp
  have := P.qp₀
  have := Fog.qp P.W
  have := Fog.qp P.W₀
  have := pq_good p P.W
  have := pq_good p P.W₀
  let f (x) := ptFn P.showIn (up p x)
  have := P.show_closed.mono
  have inj : Function.Injective f := fun x y e =>
    (low p x).symm.trans ((congrArg (down p) (app_injective P.showIn e)).trans (low p y))
  have all : tr z = Set.range f := by
    refine (congrArg tr P.range.symm).trans ?_
    rw [tr_range]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      exact ⟨down p x, congrArg (ptFn P.showIn) (high p x)⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
  let S := Set.range (ptMap P.incl)
  have part : tr z₀ = f '' tr S := by
    refine (congrArg tr P.range₀.symm).trans ?_
    unfold S
    rw [tr_range, tr_range]
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      refine ⟨_, ⟨down p x, rfl⟩, ?_⟩
      unfold f
      change ptFn P.showIn (up p (ptFn P.incl _)) = _
      rw [high_map, high]
      rfl
    · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      refine ⟨up p x, ?_⟩
      exact congrArg (ptFn P.showIn) (high_map p P.incl x).symm
  have img : tr z \ tr z₀ = f '' tr Sᶜ := by
    rw [all, part]
    exact (Set.image_compl_eq_range_sdiff_image inj (tr S)).symm
  have os : IsOpen Sᶜ := P.incl_closed.pt.isClosed_range.isOpen_compl
  have c : IsLocallyClosed (tr Sᶜ) := (os.preimage (rat_cont _)).isLocallyClosed
  have := PlotAPI.locus_good os.isLocallyClosed
  apply F.support P.incl_closed _ ht
  apply (Hot.on (patch_locus os.isLocallyClosed.cstr) c).mp
  have fp : Pol Set.univ f := (up_pol p).post P.showIn
  refine Hot.pull c hz fp.sub (by rw [img]; exact inj.injOn.bijOn_image) ?_ h
  intro g _ r
  have q : Pol _ (fun y => up p (g y)) := .of_closed p P.show_closed r
  exact (q.post (perfection.proj p P.W)).congr (fun _ _ => (low p _).symm)

variable {n : ℕ}

omit [BM (Space k)] [Fog k] in
variable (p) in
include p in
lemma Cell.qp (c : Cell X n) : QP X := by
  obtain ⟨_, _, _, _, o⟩ := c
  exact Helper.qp p o

section
omit [CharP k p] [IsAlgClosed k] [Helper p k]

lemma nat_finite (n : ℕ) : (n : WithBot ℕ∞) ≠ ⊤ := by
  rw [← WithBot.coe_natCast, ← WithBot.coe_top, Ne, WithBot.coe_eq_coe]
  simp

lemma uw_nat (n : ℕ) : unwt n = (n : ℤ) := by simp [unwt]

lemma Cell.land [Box k] [Good G] (c : Cell G n) :
    IsPreirreducible (Set.univ : Set G.BasePts) ∧
    wt (Set.univ : Set G.BasePts) = (n : ℤ) ∧ dim G = n := by
  obtain ⟨ι, _, rfl, j, o⟩ := c
  have := Box.qp (k := k) ι
  have := Fog.qp (AffSpace (pt k) ι)
  have ir := (Box.ir (k := k) ι).2
  have op := open_range o
  have em : IsOpenEmbedding (ptFn j) := ⟨(open_patch o).emb op.isLocallyClosed, op⟩
  refine ⟨ir.preimage em, ?_⟩
  have d : closure (Set.range (ptFn j)) = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    simpa using subset_closure_inter_of_isPreirreducible_of_isOpen ir op
      ⟨_, Set.mem_univ _, ⟨1, rfl⟩⟩
  have w := ((Pol.of j).wt_eq isOpen_univ.isLocallyClosed em.injective.injOn).symm
  rw [Set.image_univ, ← wt_closure (Set.range (ptFn j)), d, Box.wt_plane] at w
  refine ⟨w, ?_⟩
  rw [wt_univ, ← uw_nat] at w
  have u := PlotAPI.finite G
  have v : (Nat.card ι : WithBot ℕ∞) ≠ ⊤ := nat_finite _
  exact le_antisymm ((unwt_le u v).mp w.le) ((unwt_le v u).mp w.ge)

lemma bound [Good X] : ∃ d, dim X ≤ dimBound d := by
  have h : ∃ d : ℤ, mass (Set.univ : Set X.Pt) ≤ ↑d := by
    cases mass (Set.univ : Set X.Pt)
    · exact ⟨0, bot_le⟩
    · exact ⟨_, le_rfl⟩
  obtain ⟨d, r⟩ := h
  exact ⟨_, by simpa using mass_le_int.mp r⟩

end

namespace Mover

variable {d : Driver G A} {a : Ac (G.perfection p) X}
variable {s₀ : Set X.Pt} {g m₀ : ℕ}

section
variable [Good X] [Good G] [Good (G.perfection p)]
omit [Helper p k]

lemma orbit_mass (x : X.BasePts) :
    m₀ ≤ dimSet (a.orbitSet x) ↔
      (m₀ : ℤ) ≤ wt ((band p a).orbit ⊤ x) := by
  have e : tr (a.orbitSet x) = (band p a).orbit ⊤ x := by
    rw [Ac.orbitSet, tr_range]
    apply Set.Subset.antisymm
    · rintro _ ⟨y, rfl⟩
      rw [Ac.orbitMap_base]
      refine ⟨down p y, trivial, ?_⟩
      change a.act (up p (down p y)) x = _
      rw [high]
    · rintro _ ⟨u, _, rfl⟩
      exact ⟨up p u, a.orbitMap_base ..⟩
  have c : IsConstructible (a.orbitSet x) := cp_range _
  rw [← e, wt_tr c, ← uw_nat]
  exact (unwt_le (nat_finite _) (dim_ne_top _)).symm

omit [Good X] in
lemma modest [IsScheme X] [Good (A.perfection p)] (h : Mover p d a s₀ g m₀) (x : X.BasePts) :
    d.stride.Modest (band p a) x := by
  let i (y : A.BasePts) := ratPt (up p y)
  have inj : Function.Injective i := fun y z e =>
    (low p _).symm.trans ((congrArg (down p) (PlotAPI.inj _ e)).trans (low p _))
  apply ((h.small x).preimage inj.injOn).subset
  rintro _ ⟨u, ⟨_, hx⟩, rfl⟩
  refine ⟨ratPt (up p u), (a.base_mem_stabilizerSet x _).mpr hx, ?_⟩
  change ptMap _ _ = ratPt (up p (ptFn d.f u))
  rw [high_map]
  rfl

end

lemma extend [QP G] (h : Mover p d a s₀ g m₀) (P : Space k) (hp : PerfectQP P) :
    Mover p d (a.prod (.trivial _ P)) (ptMap prod.fst ⁻¹' s₀) g m₀ := by
  let b := a.prod (.trivial _ P)
  refine ⟨h.cells, h.affine, h.split, h.approx, Helper.prod p h.pq hp, ?_, ?_, ?_, ?_⟩
  · intro Q R hz hb
    exact Helper.join h.pq hp (fun r => h.twists r hz hb) R
  · exact ⟨h.basic.closed.preimage (continuous_ptMap _), fun v x hx => h.basic.stable v x.1 hx⟩
  · have := Fog.probe h.pq
    have := Fog.probe hp
    have := Fog.qp G
    have := pq_good p G
    intro x hx
    apply (orbit_mass x).mpr
    refine ((orbit_mass _).mp (h.height x.1 hx)).trans
      ((wt_mono ?_).trans (wt_image prod.fst _))
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  · intro x
    refine (h.small x.1).subset (Set.image_mono ?_)
    intro y he
    have sq : b.orbitMap x ≫ prod.fst = a.orbitMap x.1 := rfl
    change ptMap (b.orbitMap x) y = ratPt x at he
    change ptMap (a.orbitMap x.1) y = ratPt x.1
    rw [← sq, ptMap_comp, he]
    rfl

variable {Q : FreeRep G} {Z₀ : Set X.Pt}

omit [BM (Space k)] [Fog k] [Helper p k] in
lemma inner (h : Mover p d a s₀ g m₀) (hz : Stable a Z₀) :
    Stable a (Z₀ ∩ s₀) :=
  ⟨hz.closed.inter h.basic.closed, fun v x hx =>
    ⟨hz.stable v x hx.1, h.basic.stable v x hx.2⟩⟩

omit [BM (Space k)] [Fog k] in
lemma pq_tw (h : Mover p d a s₀ g m₀) (R : Twist p a Q) : PerfectQP R.T := by
  have := Helper.qp p Q.isOpen
  have := Q.qp
  have := Helper.scheme p (Helper.pq (p := p) Q.U)
  exact h.twists R inferInstance (Helper.pq _)

variable [QP G]

lemma models (h : Mover p d a s₀ g m₀) (R : Twist p a Q) (hz : Stable a Z₀) :
    PerfectQP R.T ∧ IsClosed (R.locus Z₀) ∧
    ptMap R.proj ⁻¹' R.locus Z₀ = ptMap prod.snd ⁻¹' Z₀ ∧
    Nonempty (R.chart (Z₀ ∩ s₀) Z₀) := by
  have := Helper.qp p Q.isOpen
  have := Fog.qp Q.U
  have := pq_good p Q.U
  have := Q.qp
  have := pq_good p Q.B
  have rt := h.pq_tw R
  have := Fog.probe rt
  have := Helper.scheme p rt
  have := pq_good p G
  have := Fog.qp G
  have := Fog.probe h.pq
  obtain ⟨u, v⟩ := Relay.locus R hz
  exact ⟨rt, u, v, Helper.pair rt (Relay.locus R (h.inner hz)).1 u
    (Set.image_mono (Set.preimage_mono Set.inter_subset_left))⟩

variable [Box k] [Sight k]

lemma supported (F : Fuel k) (h : Mover p d a s₀ g m₀)
    (hz : Stable a Z₀) (z : ℤ) (sz : dimSet Z₀ ≤ dimBound z)
    (i : ℤ) (t : ℕ) (ht : i+t < m₀) (Q : FreeRep G)
    (high : Q.High (z - i + 1))
    (R : Twist p a Q) (W : R.chart (Z₀ ∩ s₀) Z₀) :
    F.book.Equi W.incl (i + Q.dim - g) t := by
  have := Helper.qp p Q.isOpen
  have := Fog.qp Q.U
  have := pq_good p Q.U
  have := Q.qp
  have := pq_good p Q.B
  have rt := h.pq_tw R
  have := Fog.probe rt
  have := Helper.scheme p rt
  have := pq_good p G
  have := Fog.qp G
  have := Fog.probe h.pq
  have := Helper.scheme p h.pq
  obtain ⟨w, _, cell, add⟩ := h.cells
  have := cell.qp p
  have := Fog.qp A
  have := pq_good p A
  let s := tr Z₀ \ tr (Z₀ ∩ s₀)
  have hz' := h.inner hz
  have lc : IsLocallyClosed s :=
    ((hz.closed.preimage (rat_cont _)).isLocallyClosed.inter
      (hz'.closed.preimage (rat_cont _)).isOpen_compl.isLocallyClosed)
  have st : (band p a).Stays ⊤ s := (stays hz).inter (stays hz').compl
  have e : tr (R.locus Z₀) \ tr (R.locus (Z₀ ∩ s₀)) = (bond R).field s := by
    rw [tracing R hz.closed.isLocallyClosed.cstr, tracing R hz'.closed.isLocallyClosed.cstr]
    exact ((bond R).diff (stays hz) (stays hz')).symm
  have large : (band p a).Large ⊤ s m₀ := by
    intro x hx
    exact (orbit_mass x).mp (h.height x (fun hs => hx.2 ⟨hx.1, hs⟩))
  have thin : Thin s z := by
    apply Thin.sub _ (Set.sdiff_subset (s := tr Z₀))
    unfold Thin
    rw [wt_tr hz.closed.isLocallyClosed.cstr, mass_le_int]
    exact sz
  obtain ⟨tone, num⟩ := Helper.tone p d Q h.affine
  have hot := (bond R).twisted tone F h.split cell.land.1 (Fog.hull A) cell.land.2.1
    st lc large (fun x _ => h.modest x) thin high
  rw [num, ← Nat.cast_add w, ← add, ← e] at hot
  exact pair_apply W (by rw [e]; exact (bond R).lc st lc) hot t (by omega)

lemma all (F : Fuel k) (h : Mover p d a s₀ g m₀) :
    Supports p F.book a s₀ g m₀ := by
  have := Fog.qp G
  have := Fog.probe h.pq
  obtain ⟨_, cell, _⟩ := h.cells
  exact ⟨cell.land.2.2, h.pq, bound, h.basic, h.approx,
    fun Q => Helper.twist _ Q h.pq, fun R => fun {_} => h.models R, h.supported F⟩

end Mover

variable (p)

theorem power [Box k] [Sight k] (F : Fuel k) : Power p F.book := by
  intro G A X _ _ d a s g m h P hp
  obtain ⟨_, cell, _⟩ := h.cells
  have := cell.qp p
  exact (h.extend P hp).all F

end OAI.NumberTheory.Langlands.LatticeModifications.Support
