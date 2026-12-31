module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt.Spring.Wind
import OAI.NumberTheory.Langlands.Steam
import OAI.NumberTheory.Langlands.AG.ChartedClosedPts
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt

open Langlands

open Langlands.AG Space Wall Brackish _root_.CategoryTheory

variable {R : Roster} {D : Setting R} {S : Shape R} {O : Layer S} [NeZero O.level]
  {σ : Type} {d : ℕ}

open Set
variable {ω : Brine D}

private lemma mono {s t : Set D.Stone} (hs : IsClopen s) (ht : IsClopen t) (e : s ⊆ t) :
    ω.val s ≤ ω.val t := by
  rw [← union_sdiff_cancel e,ω.union hs (ht.diff hs) disjoint_sdiff_right]
  exact le_self_add

private lemma finite_local {s : Set D.Stone} (hs : IsClopen s) (h : ∀ x ∈ s,
    ∃ t, IsClopen t ∧ x ∈ t ∧ ω.val t ≠ ⊤) : ω.val s ≠ ⊤ := by
  classical
  choose t ht tm tf using show ∀ x : s, ∃ t, IsClopen t ∧ x.val ∈ t ∧ ω.val t ≠ ⊤ from
    fun x => h x x.prop
  obtain ⟨f,e⟩ := hs.isClosed.isCompact.elim_finite_subcover t (fun x => (ht x).isOpen)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,tm _⟩)
  suffices IsClopen (⋃ i ∈ f, t i) ∧ ω.val (⋃ i ∈ f, t i) ≠ ⊤ from
    (lt_of_le_of_lt (mono hs this.1 e) (lt_top_iff_ne_top.mpr this.2)).ne
  clear e
  induction f using Finset.induction_on with
  | empty => simp [ω.empty,isClopen_empty]
  | @insert a f _ ih =>
    rw [Finset.set_biUnion_insert]
    refine ⟨(ht _).union ih.1,?_⟩
    rw [← union_sdiff_self,ω.union (ht _) (ih.1.diff (ht _)) disjoint_sdiff_right]
    exact ENNReal.add_ne_top.mpr ⟨tf _, ne_top_of_le_ne_top ih.2 (mono (ih.1.diff (ht _)) ih.1 sdiff_subset)⟩

omit [NeZero O.level] in
private lemma plaque (r : Reading D O) (b : Badge S (baseAlg R.k)) (x) :
    IsClopen {a | r.lands b a = x} := by
  let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  have h (y) : IsOpen {a | r.lands b a = y} := r.lc _ _
  refine ⟨isOpen_compl_iff.mp ?_, h _⟩
  refine isOpen_iff_forall_mem_open.mpr fun a ha => ⟨_, ?_, h _, rfl⟩
  exact fun _ e v => ha (Eq.trans e.symm v)

variable {O' : Layer S} {C : Coast D O σ d} {C' : Coast D O' σ d}


local notation "showing(" C ")" => (GD.Pixel.inc (Coast.s C) ≫ Stage.map (Deck.special (Coast.Y C)))
local notation "reach(" C ")" => range (ptMap showing(C))

omit [NeZero O.level] in
lemma Floe.square (u : Floe C' C) :
    IsPullback showing(C') u.a u.p.sp showing(C) :=
  u.pixel.paste_horiz u.sp

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)] [ChartChow R.k] [ChartDimAPI R.k]

private lemma mild_image (h : Spring C) :
    MildOn C.r ω C.s ↔ Mild ω C.r reach(C) := by
  constructor
  · intro m b x hx
    by_cases ne : {i | C.r.lands b i = x}.Nonempty
    · obtain ⟨i,hi⟩ := ne
      change C.r.lands b i = x at hi
      obtain ⟨y,rfl⟩ := h.stage.charted.exists_ratPt_lift h.charted hx
      exact m ⟨b,C.s.inc.app y,by simpa [hi, Special.base] using (C.r.spBase_lands b i).symm⟩
        (C.s.mem (point y ⊥))
    · rw [not_nonempty_iff_eq_empty.mp ne, ω.empty]; exact ENNReal.zero_ne_top
  · intro m x hx
    obtain ⟨p,e⟩ : point x.pt ⊥ ∈ range (ptMap C.s.inc) := C.s.range.symm ▸ hx
    exact m x.badge (C.Y.special.map.app x.pt) ⟨p,by rw [ptMap_comp,e]; rfl⟩

lemma Scoop.good (h : Spring C) {ν} (t : Scoop C ω ν) :
    MildOn C.r ω C.s := by
  apply (mild_image h).mpr
  rw [← t.image]
  rintro b x ⟨p,e⟩
  exact t.mild b x (by rw [← e,ptMap_comp]; exact t.port.mem _)

lemma Spring.scoop (h : Spring C) (ν : D.Trace)
    (sc : ∀ p : O.spAct.gd.Pixel, Mild ω C.r p.set → ∃ μ, Scoped C.r p ν μ)
    (m : MildOn C.r ω C.s) : Nonempty (Scoop C ω ν) := by
  let p : O.spAct.gd.Pixel :=
    ⟨reach(C), C.proper.universallyClosed.isClosedMap.isClosed_range, h.stage.stable⟩
  have hm : Mild ω C.r p.set := (mild_image h).mp m
  obtain ⟨μ,hμ⟩ := sc p hm
  obtain ⟨z,hz⟩ := h.wet.exists
  have through : ∀ x, ptMap showing(C) x ∈ p.set := mem_range_self
  let f := p.lift C.s.reduced through
  refine ⟨p, hm, μ, hμ, f, rfl, ?_, h.dim, z, hz⟩
  obtain ⟨F,hF⟩ := h.stage.cart
  refine ⟨h.stage.charted, C.proper.base (u := 𝟙 _) (v := p.inc) ?_,
    p.liftMap C.s.reduced F through,
    Cup.Cart.of_trans (F := _ ) ?_ (p.cart_map h.charted h.airy)⟩
  · have := (p.closed_inc h.charted).mono
    exact IsPullback.of_horiz_isIso_mono ⟨Category.id_comp _⟩
  · exact hF

lemma Floe.mild [NeZero O'.level] (u : Floe C' C) (h : Spring C) (h' : Spring C') :
    MildOn C.r ω C.s ↔ MildOn C'.r ω C'.s := by
  rw [mild_image h, mild_image h', u.square.range_ptMap]
  let : PerfectRing (baseAlg R.k) R.p := inferInstanceAs (PerfectRing R.k R.p)
  have reads (b : Badge S (baseAlg R.k)) (i) :
      u.p.sp.app (C'.r.lands b i) = C.r.lands b i := u.reads _ _
  constructor
  · intro m b x hx
    refine ne_top_of_le_ne_top (m b (u.p.sp.app x) hx)
      (mono (plaque ..) (plaque ..) ?_)
    exact fun i e => (reads b i).symm.trans (congrArg u.p.sp.app e)
  · intro m b x hx
    refine finite_local (plaque ..) ?_
    rintro i (rfl : C.r.lands b i = x)
    exact ⟨_, plaque .., rfl, m b _ (by rw [← reads] at hx; exact hx)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Salt
