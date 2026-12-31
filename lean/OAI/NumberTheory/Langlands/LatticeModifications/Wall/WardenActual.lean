module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Brooch

/-!
# Actual labels and synthetic hue accessibility
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory AG AG.Space MulOpposite

variable {R : Roster} {D : Setting R} {S : Shape R}

/-- Saturation by a subgroup preserves plaques. -/
def Gust (D : Setting R) (U : Subgroup R.JAll) : Prop :=
  ∀ s : Set D.D, s ∈ D.plaques.large → {x | ∃ j ∈ U, op j • x ∈ s} ∈ D.plaques.large

def haze (U : Subgroup R.JAll) (s : Set D.Stone) : Set D.Stone :=
  D.plaques.extend {x | ∃ j ∈ U, D.plaques.diagram (op j • x) ∈ s}

namespace Gust

variable {U : Subgroup R.JAll} (w : Gust D U) {s : Set D.Stone} (hs : IsClopen s)

include w hs

lemma clopen : IsClopen (haze U s) :=
  D.plaques.clopen_extend (w _ (D.plaques.diagram_preimage_mem hs))

lemma actual {x} :
    D.plaques.diagram x ∈ haze U s ↔
    ∃ j ∈ U, D.plaques.diagram (op j • x) ∈ s := by
  exact Set.ext_iff.mp (D.plaques.diagram_preimage_extend
    (w _ (D.plaques.diagram_preimage_mem hs))) x

lemma shift : ∀ j ∈ U, ∀ x, op j • x ∈ haze U s ↔ x ∈ haze U s := by
  have f (j) (hj : j ∈ U) :
      haze U s ⊆ (fun x => op j • x) ⁻¹' haze U s := by
    refine closure_minimal ?_ ((w.clopen hs).isClosed.preimage (by fun_prop))
    rintro _ ⟨x, ⟨k, hk, hkx⟩, rfl⟩
    change op j • D.plaques.diagram x ∈ haze U s
    rw [← D.plaques.diagram_smul, w.actual hs]
    refine ⟨j⁻¹ * k, U.mul_mem (U.inv_mem hj) hk, ?_⟩
    rwa [← mul_smul, ← op_mul, mul_inv_cancel_left]
  intro j hj x
  refine ⟨fun h => ?_, fun h => f j hj h⟩
  have hh : op j⁻¹ • (op j • x) ∈ haze U s := f j⁻¹ (U.inv_mem hj) h
  simpa using hh

omit w in
lemma subset : s ⊆ haze U s := by
  calc
    _ = _ := (D.plaques.extend_preimage_diagram hs).symm
    _ ⊆ haze U s := by
      refine closure_mono (Set.image_mono fun x h => ?_)
      exact ⟨1, U.one_mem, by simpa using h⟩

lemma haze_of_hue {x δ} (h : Cohue U x δ) (hx : x ∈ s) : δ ∈ haze U s :=
  (h _ (w.clopen hs) (w.shift hs)).mp (subset hs hx)

omit w hs in
lemma closed_hue :
    IsClosed {z : D.Stone × D.Stone | Cohue U z.1 z.2} := by
  unfold Cohue
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun s => isClosed_iInter fun h => isClosed_iInter fun _ => ?_
  rw [show {z | z.1 ∈ s ↔ z.2 ∈ s} = (s ×ˢ s ∪ sᶜ ×ˢ sᶜ) from Set.ext fun _ => by
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_compl_iff]
    tauto]
  exact (h.isClosed.prod h.isClosed).union (h.compl.isClosed.prod h.compl.isClosed)

lemma mem_haze {δ} :
    δ ∈ haze U s ↔ ∃ x ∈ s, Cohue U x δ := by
  refine ⟨?_, fun ⟨_, a, b⟩ => w.haze_of_hue hs b a⟩
  have inc : haze U s ⊆ Prod.snd '' {z : D.Stone × D.Stone | z.1 ∈ s ∧ Cohue U z.1 z.2} := by
    refine closure_minimal ?_ ((((hs.isClosed.preimage continuous_fst).inter closed_hue).isCompact.image continuous_snd).isClosed)
    rintro _ ⟨x, ⟨j, hj, hx⟩, rfl⟩
    rw [D.plaques.diagram_smul] at hx
    exact ⟨(op j • D.plaques.diagram x, D.plaques.diagram x), ⟨hx, fun _ _ h => h j hj _⟩, rfl⟩
  intro h
  obtain ⟨⟨x,_⟩, ⟨a,b⟩, rfl⟩ := inc h
  exact ⟨x,a,b⟩

end Gust

namespace Clasp
open Rain

variable (c : Clasp S) (O : Screen D S) (h : (O.level : ℕ∞) ≤ c.l)

structure Actual (d : D.D) (P : Prism R.k) (y : c.markedSpace O h P.R)
    (i : Inspector S P.R) : Prop where
  low : (S.forget le_top).app i.x = c.f.app y.1.2
  rel : c.rel P i y.1.2
  pick : O.reading.pick i (D.plaques.diagram d) = y.1.1

def actualLocus (d : D.D) : Set (c.markedSpace O h).Pt :=
  {p | ∃ P y i, c.Actual O h d P y i ∧ point y P.star = p}

def actualStratum (B : Set R.I) (d : D.D) : Set (c.markedSpace O h).Pt :=
  {p | ∃ P y i, c.Actual O h d P y i ∧ point y P.star = p ∧ rainBasic P i.x = B}

lemma pick_clopen {P : Prism R.k} (i : Inspector S P.R) (x) :
    IsClopen {δ | O.reading.pick i δ = x} :=
  ⟨isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun δ ne =>
    ⟨_, fun _ he h => ne (he.symm.trans h), O.reading.lc i (O.reading.pick i δ), rfl⟩), O.reading.lc i x⟩

/-- At a partial marking, the locus for an **actual** label equals
the synthetic one at its diagram. Even every synthetic one occurs this way. -/
structure EveryDay : Prop where
  locus (d) : c.actualLocus O h d = c.locus O h (D.plaques.diagram d)
  stratum (B d) : c.actualStratum O h B d = c.stratum O h B (D.plaques.diagram d)
  see (δ) : ∃ d, c.locus O h δ = c.actualLocus O h d ∧
    ∀ B, c.stratum O h B δ = c.actualStratum O h B d

def Steady : Prop :=
  ∀ δ, IsOpen {x | c.locus O h δ = c.locus O h x ∧
    ∀ B, c.stratum O h B δ = c.stratum O h B x}

def Turns : Prop :=
  ∀ (P i z), c.rel P i z → ∀ j ∈ c.U, c.rel P (j • i) z

lemma everyDay (s : c.Steady O h) (t : c.Turns) (w : Gust D c.U) :
    c.EveryDay O h := by
  have toReal {P y i d x} (z : c.Spark O h (D.plaques.diagram d) P y i x) :
      ∃ a, c.Actual O h d P y a ∧ a.x = i.x := by
    have u := pick_clopen O i y.1.1
    obtain ⟨j,hj,e⟩ := (w.actual u).mp (w.haze_of_hue u z.hue z.pick)
    refine ⟨j • i, ⟨z.low, t _ _ _ z.rel j hj, ?_⟩, rfl⟩
    rw [O.reading.shift, ←D.plaques.diagram_smul]
    exact e
  have loc (d) : c.actualLocus O h d = c.locus O h (D.plaques.diagram d) := by
    ext; constructor
    · rintro ⟨P,y,i,a,rfl⟩
      exact ⟨P,y,i,_, ⟨a.low,a.rel,fun _ _ _ => Iff.rfl,a.pick⟩, rfl⟩
    · rintro ⟨P,y,i,_,a,rfl⟩
      obtain ⟨_,b,-⟩ := toReal a
      exact ⟨_,_,_,b,rfl⟩
  have str (B d) : c.actualStratum O h B d = c.stratum O h B (D.plaques.diagram d) := by
    ext; constructor
    · rintro ⟨P,y,i,a,rfl,e⟩
      exact ⟨P,y,i,_, ⟨a.low,a.rel,fun _ _ _ => Iff.rfl,a.pick⟩, rfl,e⟩
    · rintro ⟨P,y,i,_,a,rfl,e⟩
      obtain ⟨_,b,f⟩ := toReal a
      exact ⟨_,_,_,b,rfl,by rwa [f]⟩
  refine ⟨loc,str,fun δ => ?_⟩
  simp only [loc,str]
  exact D.plaques.denseRange_diagram.exists_mem_open (s δ) ⟨δ,rfl,fun _ => rfl⟩

end Clasp

variable {B : Set R.I} {q : Eon} {a : ℕ}

structure ActualLaw (S : Shape R) : Prop where
  op {B : Set R.I} {q : Eon} {a : ℕ} (h : q.Valid (S.arrow B) a) :
    IsOpen (h.brooch.U : Set R.JAll)
  everyDay {D : Setting R} {O : Screen D S} (v : O.Valid)
    {B : Set R.I} {q : Eon} {a : ℕ} (h : q.Valid (S.arrow B) a)
    (e : (O.level : ℕ∞) ≤ q.l) :
    Gust D h.brooch.U → h.brooch.EveryDay O e

lemma Eon.Valid.brooch_op [J.HaveValid] (h : q.Valid (S.arrow B) a) :
    IsOpen (h.brooch.U : Set R.JAll) :=
  ((R.arrow B).isCO_keystone q.t).isOpen.preimage
    (show Continuous (R.aim B) from continuous_pi fun i => continuous_apply i.1)

lemma Eon.Valid.brooch_turns [(S.arrow B).EchoLaw] (h : q.Valid (S.arrow B) a) :
    h.brooch.Turns := by
  rintro P i z ⟨l,b,d,m⟩ j hj
  have k := ((S.arrow B).exchange h.fits h.sign_safe b _ m (R.aim B j)).mpr hj
  exact ⟨l,_,(b.smul_inspector _).trans (by rw [d];rfl),k⟩

open Filter

namespace Clasp

/-- One can always use a representative satisfying P when matching a synthetic label. -/
def Delegates (c : Clasp S) (O : Screen D S) (h : (O.level : ℕ∞) ≤ c.l)
    (P : D.D → Prop) : Prop :=
  ∀ δ, ∃ d, P d ∧ c.locus O h δ = c.actualLocus O h d ∧
    ∀ B, c.stratum O h B δ = c.actualStratum O h B d

end Clasp

/-- At fixed marker bound and varying precision, it suffices to consider finitely many
actual labels. -/
def FewDays (S : Shape R) : Prop :=
  ∀ {D : Setting R} {O : Screen D S} (_v : O.Valid) (B : Set R.I) (a : ℕ),
    ∃ s : Set D.D, s.Finite ∧
    ∀ᶠ q in Eon.high, ∀ (h : q.Valid (S.arrow B) a) (e : (O.level : ℕ∞) ≤ q.l) d,
      ∃ d' ∈ s, h.brooch.actualLocus O e d = h.brooch.actualLocus O e d' ∧
        ∀ B', h.brooch.actualStratum O e B' d = h.brooch.actualStratum O e B' d'

lemma FewDays.delegates (f : FewDays S) {O : Screen D S} (v : O.Valid)
    (P : (q : Eon) → q.Valid (S.arrow B) a → (O.level : ℕ∞) ≤ q.l → D.D → Prop)
    (good : ∀ d, ∀ᶠ q in Eon.high, ∀ h e, P q h e d) :
    ∀ᶠ q in Eon.high, ∀ h e, (h : q.Valid (S.arrow B) a).brooch.EveryDay O e →
      h.brooch.Delegates O e (P q h e) := by
  obtain ⟨s,fin,p⟩ := f v B a
  filter_upwards [p,(eventually_all_finite fin).mpr (fun d _ => good d)] with q u g h e w δ
  obtain ⟨d,l,t⟩ := w.see δ
  obtain ⟨d',m,l',t'⟩ := u h e d
  exact ⟨d',g d' m h e,l.trans l',fun _ => (t _).trans (t' _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
