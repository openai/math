module

public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Atlas
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Tests
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Spec

/-!
# Depth reduction for pointed configurations

Fix a finite configuration over the field, including zero as a puncture.
For each state `v` (list of distinct nonzero punctures) of depth at most `N`
we sum a collection of path entries, all using the one-letter column at the
zero puncture. `entry` is this sum, and satisfies a recursion in terms of
edges between states; this is where we exploit the invariance under extending
the trailing zeros of normal words from Frame.lean.

Its leading term is a clean test: diagonal label at each vertex is the logarithm
of a point relative to the source; each transition uses a single edge function
`jump` evaluated on the ratio of two successive points. All extraneous terms
are lower depth. In particular one family of transitions that would have
the critical change of depth is absorbed using `tangent_test_mem`.

Thus one can recover these clean tests from ordinary-path entries, provided
tests of smaller depth have already been reached (`Run.clean_mem`).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.PathSpan

open Curves Curves.Series NumberField

abbrev Family := ∀ L, Atlas L

variable {F J : Type} [Field F] {N : ℕ}

def Family.frames (A : Family) (F : Type) [Field F] : PathFrames F where
  mats c L σ := (((A L).net (c.poles σ)).frame
    (port (σ c.tgt)) (port (σ c.src))).mat
  isPathMatrix c L σ := (A L).isPathMatrix (c.poles σ)
    (port (σ c.tgt)) (port (σ c.src)) (c.target σ).property (c.source σ).property

def highVec (N : ℕ) (A : Family) (r : F) (i : High F N) : ℂ :=
  (A (2*N+1)).fn i.2 (i.1.embedding r)

def jump (N : ℕ) (A : Family) (d : ObsData F J) (r : F) : Edge F J N :=
  (d.log (1-r), highVec N A r)

structure Run (F J : Type) [Field F] (N : ℕ) where
  A : Family
  d : ObsData F J
  pos : 0 < N
  c : Config F
  z : c.α
  zero : c.p z = 0

namespace Run

variable (r : Run F J N)

def point : List r.c.α → F
  | [] => r.c.tgt
  | b :: _ => r.c.p b

def label (v : List r.c.α) : Lo J := r.d.log (r.point v / r.c.src)

def ratio (b v) := r.point v / r.c.p b

def route : List r.c.α → List (Edge F J N × Lo J)
  | [] => []
  | b :: v => (jump N r.A r.d (r.ratio b v), r.label v) :: route v

@[simp] lemma route_length (v) : (r.route v).length = v.length := by
  induction v <;> simp_all [route]

structure Valid (v : List r.c.α) : Prop where
  len : v.length ≤ N
  avoids : r.z ∉ v
  nodup : v.Nodup

lemma valid_nil : r.Valid [] := ⟨by simp, by simp, by simp⟩

variable {r} {u v : List r.c.α} {b : r.c.α}

lemma Valid.sub (h : r.Valid v) (hu : u.Sublist v) : r.Valid u :=
  ⟨hu.length_le.trans h.len, fun hx => h.avoids (hu.subset hx), h.nodup.sublist hu⟩

lemma Valid.tail (h : r.Valid (b::v)) : r.Valid v := h.sub (by simp)

lemma Valid.nz (h : r.Valid v) : r.point v ≠ 0 := by
  rw [← r.zero]
  cases v with
  | nil => exact r.c.tgt_ne _
  | cons b _ =>
    rw [point]
    exact r.c.p.injective.ne fun e => h.avoids (List.mem_cons.mpr (.inl e.symm))

lemma Valid.ne_prev (h : r.Valid (b::v)) : r.point v ≠ r.c.p b := by
  cases v with
  | nil => exact r.c.tgt_ne _
  | cons a _ =>
    rw [point]
    exact r.c.p.injective.ne fun e => (List.nodup_cons.mp h.nodup).1
      (List.mem_cons.mpr (.inl e.symm))

lemma src_ne (r : Run F J N) : r.c.src ≠ 0 := r.zero ▸ r.c.src_ne r.z

lemma Valid.label (h : r.Valid (b::v)) :
    r.label v = r.label (b::v) + r.d.log (r.ratio b v) := by
  have hb : r.c.p b ≠ 0 := h.nz
  rw [Run.label, Run.label, point, ratio,
    ← r.d.log_mul (div_ne_zero hb r.src_ne) (div_ne_zero h.tail.nz hb)]
  congr 1
  field_simp

variable (r)

abbrev atlas := r.A (2*N+1)
abbrev net (σ) := r.atlas.net (r.c.poles σ)
abbrev x (σ : F →+* ℂ) := port (σ r.c.tgt)
abbrev y (σ : F →+* ℂ) := port (σ r.c.src)
abbrev mat (σ) := ((r.net σ).frame (r.x σ) (r.y σ)).mat

lemma head_eq (σ v) :
    headPort (r.c.poles σ) (r.x σ) v = port (σ (r.point v)) := by cases v <;> rfl

lemma pole_eq (σ b) : r.c.poles σ b = σ (r.c.p b) := rfl

@[simp] lemma pole_zero (σ) : r.c.poles σ r.z = 0 := by rw [pole_eq, r.zero, map_zero]

def edgeScalar (v u) (a : Letter F J) :=
  let σ := r.d.emb a
  (r.net σ).edge (r.d.op a) (r.x σ) (r.y σ) r.z v u

lemma finite_low_D (s t : Port) (l k : List r.c.α) :
    {j | (r.net r.d.σ).D (r.d.op (.low j)) s t (W k) l ≠ 0}.Finite := by
  rcases le_or_gt l.length (2*N+1) with hl|hl
  case inr => simp [apply_of_length_gt _ hl]
  rcases le_or_gt k.length (2*N+1) with hk|hk
  case inr => simp [W_of_length_gt hk]
  let i : Word r.c.α (2*N+1) := ⟨l, hl⟩
  let p : Word r.c.α (2*N+1) := ⟨k, hk⟩
  let f := (r.net r.d.σ).frame s t
  change {j | f.D (r.d.op (.low j)) (W p) i ≠ 0}.Finite
  simp_rw [WFrame.D_W, Op.mat]
  change {j | (if f.mat.deg i - f.mat.deg p = 1 then
    r.d.κ (tatePeriod * f.mat.unip i p) j else 0) ≠ 0}.Finite
  by_cases e : f.mat.deg i - f.mat.deg p = 1
  · simp_rw [ite_eq_left e]; exact Finsupp.hasFiniteSupport _
  · simp_rw [ite_eq_right e]; simp

lemma edgeFinite (v u) : {j | r.edgeScalar v u (.low j) ≠ 0}.Finite := by
  simp only [edgeScalar, ObsData.emb, Net.edge, ObsData.op_wt, Letter.wt_low]
  by_cases h : v = u
  · simp_rw [ite_eq_left h, ← W_nil]
    exact r.finite_low_D ..
  · simp_rw [ite_eq_right h]
    exact r.finite_low_D ..

def edge (v u : List r.c.α) : Edge F J N := pack N _ (r.edgeFinite v u)

lemma coeff_edge (v u) (a : Letter F J) (ha : a.wt ≤ N) :
    coeff a (r.edge v u) =
      (r.net (r.d.emb a)).edge (r.d.op a) (r.x (r.d.emb a)) (r.y (r.d.emb a)) r.z v u :=
  coeff_pack (f := r.edgeScalar v u) a ha

lemma edge_length {a} (ha : a.wt ≤ N) (h : coeff a (r.edge v u) ≠ 0) :
    v.length ≤ u.length + a.wt := by
  rw [r.coeff_edge _ _ _ ha] at h
  rw [← r.d.op_wt]
  exact Net.edge_length _ _ _ _ h

lemma low (j : J) (s t : F) (b) (hs : s ≠ r.c.p b) (ht : t ≠ r.c.p b) :
    (r.net r.d.σ).D (r.d.op (.low j)) (port (r.d.σ s)) (port (r.d.σ t)) 1 [b] =
      r.d.log ((s - r.c.p b) / (t - r.c.p b)) j := by
  let φ := Finsupp.lapply j ∘ₗ r.d.κ
  obtain ⟨z,hz,e⟩ := r.atlas.low (r.c.poles r.d.σ) φ (by simp [φ, r.d.kill])
    (by omega) (port (r.d.σ s)) (port (r.d.σ t)) b
    (r.d.σ.injective.ne hs) (r.d.σ.injective.ne ht)
  rw [← r.d.κ_eq_log (x := z) (by rw [map_div₀,map_sub,map_sub]; exact hz)]
  exact e

lemma edge_diag (h : r.Valid v) : r.edge v v = light (r.label v) := by
  apply edge_ext r.pos
  intro a ha
  rw [r.coeff_edge _ _ _ ha, Net.edge_diag, head_eq, ObsData.op_wt]
  cases a with
  | low j =>
    rw [Letter.wt_low, List.replicate_one, coeff_low_light, ObsData.emb, y,
      r.low j _ _ _ (by rw [r.zero]; exact h.nz) (r.c.src_ne _),
      r.zero, sub_zero, sub_zero, label]
  | high w k =>
    rw [coeff_high_light]
    exact r.atlas.pure_vanish _ _ _ _ _ (r.pole_zero _)
      ((map_ne_zero _).mpr h.nz) ((map_ne_zero _).mpr r.src_ne) _ (by simp)

lemma succ (h : r.Valid (b::v)) (hu : r.Valid u) (he : u.length = v.length)
    (a : Letter F J) (ha : a.wt ≤ N) (hs : a.wt = 1 → u.head? ≠ some b) :
    coeff a (r.edge (b::v) u) =
      if u = v then
        (r.net (r.d.emb a)).D (r.d.op a)
          (port (r.d.emb a (r.point v))) (port (r.d.emb a (r.c.p r.z))) 1
          (b :: List.replicate (a.wt - 1) r.z)
      else 0 := by
  rw [r.coeff_edge _ _ _ ha, Net.edge_succ _ _ _ _ _ he hu.avoids,
    Net.cross, head_eq, ObsData.op_wt, pole_eq]
  · rwa [ObsData.op_wt]
  · rw [ObsData.op_wt]
    have := h.tail.len
    omega

lemma edge_jump (h : r.Valid (b::v)) :
    r.edge (b::v) v = jump N r.A r.d (r.ratio b v) := by
  have hb : r.c.p b ≠ 0 := h.nz
  apply edge_ext r.pos
  intro a ha
  rw [r.succ h h.tail rfl a ha (fun _ => head_ne (List.nodup_cons.mp h.nodup).1), ite_eq_left rfl]
  cases a with
  | low j =>
    simp only [Letter.wt_low, Nat.sub_self, List.replicate_zero, coeff_low, jump,
      ObsData.emb]
    rw [r.low _ _ _ _ h.ne_prev (by rw [r.zero]; exact hb.symm), r.zero, ratio]
    rw [show (r.point v - r.c.p b) / (0 - r.c.p b) = 1 - r.point v / r.c.p b by
      field_simp; ring]
  | high w k =>
    rw [Letter.wt_high] at ha ⊢
    rw [coeff_high _ _ (by omega), jump]
    change _ = r.atlas.fn k (w.embedding (r.ratio b v))
    rw [ratio, map_div₀]
    exact r.atlas.cross (r.c.poles w.embedding) k (by omega)
      (port (w.embedding (r.point v))) r.z b (r.pole_zero _)
      ((map_ne_zero w.embedding).mpr hb) ((map_ne_zero w.embedding).mpr h.tail.nz)
      (w.embedding.injective.ne h.ne_prev)

lemma edge_tail (h : r.Valid (b::v)) (hu : r.Valid u)
    (he : u.length = v.length) (hne : u ≠ v) :
    r.edge (b::v) u = 0 ∨
      (r.label (b::v) = r.label u ∧ ∃ y, r.edge (b::v) u = light y) := by
  by_cases hs : u.head? = some b
  · right
    refine ⟨?_, (r.edge (b::v) u).1, ?_⟩
    · obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp hs
      rfl
    apply edge_ext r.pos
    rintro (j | ⟨w,k⟩) ha
    · rfl
    rw [r.succ h hu he _ ha (by simp), ite_eq_right hne, coeff_high_light]
  · left
    apply edge_ext r.pos
    intro a ha
    rw [r.succ h hu he _ ha (fun _ => hs), ite_eq_right hne, map_zero]

abbrev Index := Word r.c.α (2*N+1)

lemma deg (σ) (i : r.Index) : (r.mat σ).deg i = i.val.length :=
  WFrame.deg _ _

lemma obs_D (a) (i j : r.Index) : r.d.obs r.mat a i j =
    (r.net (r.d.emb a)).D (r.d.op a) (r.x (r.d.emb a)) (r.y (r.d.emb a)) (W j) i := by
  rw [r.d.obs_eq_mat r.mat (fun σ => funext (r.deg σ)), Net.D, WFrame.D_W]

lemma obs_sub {a i j} (h : r.d.obs r.mat a i j ≠ 0) : j.val.Sublist i.val := by
  rw [obs_D] at h
  exact Net.sublist _ _ _ _ _ _ h

def col : r.Index := ⟨[r.z], by simp⟩

def row (v : List r.c.α) (n : ℕ) : r.Index :=
  if h : v.length ≤ n ∧ n ≤ N then
    ⟨normal r.z v (n+1-v.length), by simp; omega⟩
  else r.col

lemma row_val {n} (hv : v.length ≤ n) (hn : n ≤ N) :
    (r.row v n).val = normal r.z v (n+1-v.length) := by simp [row,hv,hn]

lemma row_len {n} (hv : v.length ≤ n) (hn : n ≤ N) :
    (r.row v n).val.length = n+1 := by rw [r.row_val hv hn, normal_length]; omega

lemma row_eq {n} (hv : r.Valid v) (hu : r.Valid u)
    (hv' : v.length ≤ n) (hu' : u.length ≤ n) (hn : n ≤ N)
    (e : r.row v n = r.row u n) : v = u := by
  replace e := congrArg BWord.val e
  rw [r.row_val hv' hn, r.row_val hu' hn] at e
  exact normal_state_eq hv.avoids hu.avoids (i := n+1-v.length) (j := n+1-u.length)
    (by omega) (by omega) (a := []) (by rwa [List.append_nil])

lemma obs_row (hv : r.Valid v) (hu : r.Valid u)
    (n) (a : Letter F J) (hu' : u.length ≤ n) (hv' : v.length ≤ a.wt + n)
    (hn : a.wt + n ≤ N) :
    r.d.obs r.mat a (r.row v (a.wt + n)) (r.row u n) = coeff a (r.edge v u) := by
  rw [r.coeff_edge _ _ _ (by omega), r.obs_D,
    r.row_val hv' hn, r.row_val hu' (by omega)]
  refine Net.D_normal _ _ _ _ hu.avoids hv.avoids (by omega) (by omega) ?_ (by omega)
  rw [ObsData.op_wt]
  omega

variable [NumberField F]

abbrev S := r.d.series r.mat

lemma series_shape {i w} (h : r.S i r.col w ≠ 0) :
    i.val.length = weight w + 1 ∧ r.z ∈ i.val := by
  constructor
  · have := r.d.series_weight r.mat h
    rw [r.deg, r.deg, show r.col.val.length = 1 from rfl] at this
    omega
  induction w generalizing i with
  | nil =>
    rw [S, ObsData.series_nil] at h
    split at h
    · subst i; exact List.mem_cons_self
    · contradiction
  | cons a w ih =>
    rw [S, ObsData.series_cons] at h
    obtain ⟨j,-,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hj
    exact (r.obs_sub hl).subset (ih hr)

def entry (v : List r.c.α) : Score F J :=
  ∑ i ∈ Finset.Icc v.length N, r.S (r.row v i) r.col

lemma entry_mem (v) : r.entry v ∈ (r.A.frames F).span r.d :=
  Submodule.sum_mem _ fun _ _ => (r.A.frames F).series_mem r.d r.c (2*N+1) _ r.col rfl

lemma entry_apply (v w) :
    r.entry v w = if v.length ≤ weight w ∧ weight w ≤ N then
      r.S (r.row v (weight w)) r.col w else 0 := by
  rw [entry, Finsupp.finsetSum_apply]
  have eq (i) (hi : i ∈ Finset.Icc v.length N)
      (ne : r.S (r.row v i) r.col w ≠ 0) : i = weight w := by
    obtain ⟨hv,hn⟩ := Finset.mem_Icc.mp hi
    have := (r.series_shape ne).1
    rw [r.row_len hv hn] at this
    omega
  split
  · exact Finset.sum_eq_single_of_mem _ (Finset.mem_Icc.mpr ‹_›)
      fun i hi ne => by_contra fun h => ne (eq _ hi h)
  · rename_i hn
    exact Finset.sum_eq_zero fun i hi => by_contra fun h =>
      hn (eq _ hi h ▸ Finset.mem_Icc.mp hi)

lemma entry_nil (v) : r.entry v [] = if v = [] then 1 else 0 := by
  rw [r.entry_apply]
  have hc : r.row [] 0 = r.col := BWord.ext (by
    rw [r.row_val (by simp) (by simp)]; rfl)
  cases v <;> simp [hc, S, ObsData.series_nil]

omit [NumberField F] in
def subs (r : Run F J N) (v : List r.c.α) := v.sublists.toFinset

omit [NumberField F] in
@[simp] lemma mem_subs : u ∈ r.subs v ↔ u.Sublist v := by simp [subs]

lemma entry_cons (hv : r.Valid v) (a : Letter F J) (w) (hn : a.wt + weight w ≤ N) :
    r.entry v (a::w) = ∑ u ∈ r.subs v, coeff a (r.edge v u) * r.entry u w := by
  have hw : weight w ≤ N := by omega
  simp only [entry_apply, weight_cons, hn, hw, and_true, mul_ite, mul_zero,
    ← Finset.sum_filter]
  symm
  split
  case isFalse hv' =>
    apply Finset.sum_eq_zero
    intro u hu
    have := (Finset.mem_filter.mp hu).2
    rw [show coeff a (r.edge v u) = 0 by
      by_contra h
      have := r.edge_length (by omega) h
      omega, zero_mul]
  rename_i hv'
  rw [show r.S _ _ (a::w) = _ from r.d.series_cons r.mat _ r.col a w]
  refine Finset.sum_of_injOn (fun u => r.row u (weight w)) ?_
    (fun _ _ => Finset.mem_univ _) ?_ ?_
  · intro u hu t ht
    simp only [Finset.mem_coe, Finset.mem_filter, mem_subs] at hu ht
    exact r.row_eq (hv.sub hu.1) (hv.sub ht.1) hu.2 ht.2 hw
  · intro j _ hj
    by_contra ne
    apply hj
    obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp ne
    obtain ⟨len, contains⟩ := r.series_shape hr
    have sub := r.obs_sub hl
    rw [r.row_val hv' hn] at sub
    obtain ⟨u,hu,i,hi,e⟩ := between_normal hv.avoids contains sub
    rw [e, normal_length] at len
    have hule : u.length ≤ weight w := by omega
    refine ⟨u, by simp [hu, hule], BWord.ext ?_⟩
    rw [r.row_val hule hw, e, ← len, Nat.add_sub_cancel_left]
  · intro u hu
    simp only [Finset.mem_filter, mem_subs] at hu
    rw [r.obs_row hv (hv.sub hu.1) _ _ hu.2 hv' hn]

lemma entry_rec (hv : r.Valid v) :
    r.entry v = (if v = [] then Finsupp.single [] 1 else 0) +
      ∑ u ∈ r.subs v, prepend (r.edge v u) (r.entry u) := by
  classical
  ext (_|⟨a,w⟩)
  · by_cases h : v = [] <;> simp [entry_nil, h, Finsupp.finsetSum_apply]
  have z : ((if v = [] then Finsupp.single [] 1 else 0) : Score F J) (a::w) = 0 := by
    split <;> simp
  simp only [Finsupp.add_apply, z, zero_add, Finsupp.finsetSum_apply, prepend_cons]
  by_cases h : a.wt + weight w ≤ N
  · simp only [ite_eq_left h, r.entry_cons hv a w h]
  · simp [entry_apply, h]

def move (v u : List r.c.α) : Module.End ℂ (Score F J) :=
  vertex N (r.label v) ∘ₗ prepend (r.edge v u)

lemma entry_resolve (hv : r.Valid v) :
    r.entry v = vertex N (r.label v) (if v = [] then Finsupp.single [] 1 else 0) +
      ∑ u ∈ (r.subs v).erase v, r.move v u (r.entry u) := by
  have h := r.entry_rec hv
  rw [← Finset.sum_erase_add _ _ (show v ∈ r.subs v by simp), r.edge_diag hv,
    ← add_assoc, ← sub_eq_iff_eq_add] at h
  have g := DFunLike.congr_fun (vertex_mul (F := F) (N := N) (r.label v)) (r.entry v)
  change vertex N (r.label v) (r.entry v - prepend (light (N := N) (r.label v)) (r.entry v)) =
    r.entry v at g
  rw [h, map_add, map_sum] at g
  exact g.symm

def clean (v) := test (r.label v) (r.route v)

lemma clean_nil : r.entry [] = r.clean [] := by
  have h : (r.subs []).erase [] = ∅ := by ext; simp
  rw [r.entry_resolve (r.valid_nil), h, Finset.sum_empty, add_zero, ite_eq_left rfl,
    clean, route, test]

lemma clean_cons (hv : r.Valid (b::v)) :
    r.clean (b::v) = r.move (b::v) v (r.clean v) := by
  rw [clean, route, test, move, r.edge_jump hv]
  rfl

lemma clean_wrong (hv : r.Valid (b::v)) (hu : r.Valid u)
    (hle : u.length ≤ v.length) (ne : u ≠ v) :
    r.move (b::v) u (r.clean u) ∈ layer F J N (v.length + 1) := by
  rcases hle.lt_or_eq with lt|eq
  · exact vertex_prepend_mem _ _ (test_mem _ _ (by simpa))
  rw [move, LinearMap.comp_apply, clean]
  rcases r.edge_tail hv hu eq ne with zero|⟨lab,y,edge⟩
  · simp [zero]
  rw [lab, edge]
  exact tangent_test_mem _ _ _ (by simp [eq])

lemma depth (hv : r.Valid v) :
    r.entry v - r.clean v ∈ layer F J N v.length := by
  induction v using (measure (List.length (α := r.c.α))).wf.induction with
  | h v ih =>
    cases v with
    | nil => rw [r.clean_nil, sub_self]; exact Submodule.zero_mem _
    | cons b v =>
      have ok (u) (hu : r.Valid u) (hle : u.length ≤ v.length) :
          r.move (b::v) u (r.entry u - r.clean u) ∈ layer F J N (v.length + 1) :=
        vertex_prepend_mem _ _ (layer_mono hle (ih u (show u.length < v.length+1 by omega)
          hu))
      have hv' : v ∈ (r.subs (b::v)).erase (b::v) := by simp
      rw [List.length_cons, r.entry_resolve hv, ite_eq_right (by simp), map_zero, zero_add,
        ← Finset.sum_erase_add _ _ hv', r.clean_cons hv, add_sub_assoc, ← map_sub]
      refine Submodule.add_mem _ (Submodule.sum_mem _ ?_) (ok _ hv.tail le_rfl)
      intro u hu
      simp only [Finset.mem_erase, mem_subs] at hu
      obtain ⟨hne,ne,sub⟩ := hu
      have le : u.length ≤ v.length := by
        by_contra! gt
        exact ne (sub.eq_of_length_le gt)
      rw [← sub_add_cancel (r.entry u) (r.clean u), map_add]
      exact Submodule.add_mem _ (ok u (hv.sub sub) le) (r.clean_wrong hv (hv.sub sub) le hne)

lemma clean_mem (hv : r.Valid v)
    (h : layer F J N v.length ≤ (r.A.frames F).span r.d) :
    r.clean v ∈ (r.A.frames F).span r.d := by
  simpa using Submodule.sub_mem _ (r.entry_mem v) (h (r.depth hv))

end Run

section Realize

def Contracts (σ : F →+* ℂ) (u : F) : Prop :=
  u ≠ 0 ∧ ‖σ u‖ < 1

/-- The sequence of punctures visited, followed by target. -/
def course (p : F) : List F → List F
  | [] => [p]
  | u::l => p :: course (p*u) l

@[simp] lemma course_length (p : F) (l) : (course p l).length = l.length + 1 := by
  induction l generalizing p <;> simp [course, *]

lemma course_head (p : F) (l) : (course p l).head? = some p := by cases l <;> rfl

lemma course_good (σ : F →+* ℂ) (p : F) (l) (hp : p ≠ 0)
    (hl : ∀ u ∈ l, Contracts σ u) :
    (course p l).Nodup ∧ 0 ∉ course p l ∧ ∀ u ∈ course p l, ‖σ u‖ ≤ ‖σ p‖ := by
  induction l generalizing p with
  | nil => simp [course,hp.symm]
  | cons u l ih =>
    obtain ⟨hu,lt⟩ := hl _ List.mem_cons_self
    obtain ⟨nd,nz,bnd⟩ := ih (p*u) (mul_ne_zero hp hu)
      (fun a h => hl a (List.mem_cons_of_mem _ h))
    have drop : ‖σ (p*u)‖ < ‖σ p‖ := by
      rw [map_mul,norm_mul]
      exact mul_lt_of_lt_one_right (norm_pos_iff.mpr ((map_ne_zero _).mpr hp)) lt
    rw [course]
    refine ⟨List.nodup_cons.mpr ⟨fun h => drop.not_ge (bnd _ h), nd⟩,
      by simp [hp.symm,nz], ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact le_rfl
    exact (bnd a ha).trans drop.le

variable [NumberField F]

/-- Sampled test with vertex increments and edge jumps from ratios. -/
def sample (N : ℕ) (A : Family) (d : ObsData F J) (x : Lo J) : List F → Score F J
  | [] => test (N := N) x []
  | u::l => vertex N x
      (prepend (jump N A d u) (sample N A d (x + d.log u) l))

omit [NumberField F] in
lemma Run.point_course (r : Run F J N) (p l v)
    (e : v.map r.c.p ++ [r.c.tgt] = course p l) : r.point v = p := by
  have h := course_head p l
  rw [← e] at h
  cases v <;> simpa [Run.point] using h

lemma Run.course (r : Run F J N) (p l v)
    (e : v.map r.c.p ++ [r.c.tgt] = course p l) (hv : r.Valid v) :
    r.clean v = sample N r.A r.d (r.label v) l := by
  have len : v.length = l.length := by simpa using congrArg List.length e
  induction l generalizing p v with
  | nil =>
    have : v = [] := by simpa using len
    rw [this, sample, Run.clean, Run.route]
  | cons u l ih =>
    cases v with
    | nil => simp at len
    | cons b v =>
      simp [PathSpan.course] at e
      obtain ⟨rfl,e⟩ := e
      have eu : r.ratio b v = u := by
        rw [Run.ratio, r.point_course _ _ _ e]
        exact mul_div_cancel_left₀ u hv.nz
      rw [r.clean_cons hv, Run.move, r.edge_jump hv, ih _ _ e hv.tail (by simpa using len),
        sample, hv.label, eu]
      rfl

theorem sample_mem (A : Family) (d : ObsData F J)
    (hN : 0 < N) (σ : F →+* ℂ) (p : F) (hp : Contracts σ p)
    (l : List F) (hl : ∀ u ∈ l, Contracts σ u) (len : l.length ≤ N)
    (h : layer F J N l.length ≤ (A.frames F).span d) :
    sample N A d (d.log p) l ∈ (A.frames F).span d := by
  classical
  obtain ⟨nd,nz,bnd⟩ := course_good σ p l hp.1 hl
  have away : 1 ∉ course p l := by
    intro he
    have := bnd 1 he
    rw [map_one,norm_one] at this
    exact hp.2.not_ge this
  obtain ⟨w,t,e⟩ : ∃ w t, w ++ [t] = course p l := by
    have ne : course p l ≠ [] := List.ne_nil_of_length_pos (by simp)
    exact ⟨_, _, List.dropLast_append_getLast ne⟩
  rw [← e] at nd nz away
  obtain ⟨wn,-,disj⟩ := List.nodup_append.mp nd
  simp only [List.mem_append, List.mem_singleton, not_or] at nz away
  let s := (0::w).toFinset
  have t_out : t ∉ s := by
    have : t ∉ w := fun ht => disj _ ht _ List.mem_cons_self rfl
    simp [s,Ne.symm nz.2,this]
  have one_out : 1 ∉ s := by simp [s,away.1]
  let c : Config F := {
    α := ↥s
    p := ⟨Subtype.val, Subtype.val_injective⟩
    tgt := t
    src := 1
    tgt_ne := fun i (e : t = i.val) => t_out (e.symm ▸ i.property)
    src_ne := fun i (e : 1 = i.val) => one_out (e.symm ▸ i.property)
    ne := away.2
  }
  let r : Run F J N := ⟨A,d,hN,c,⟨0,by simp [s]⟩,rfl⟩
  let v : List r.c.α := w.attachWith (· ∈ s) (fun _ h => by simp [s,h])
  have vm : v.map r.c.p = w := by
    change (List.attachWith _ _ _).map Subtype.val = w
    simp
  have eq : v.map r.c.p ++ [r.c.tgt] = course p l := by rw [vm]; exact e
  have lv : v.length = l.length := by simpa using congrArg List.length eq
  have hv : r.Valid v := by
    refine ⟨lv.trans_le len, ?_, .of_map r.c.p (by rwa [vm])⟩
    intro he
    exact nz.1 (by rw [← vm]; exact List.mem_map.mpr ⟨r.z,he,r.zero⟩)
  have ht := r.clean_mem hv (by rw [lv]; exact h)
  rw [r.course _ _ _ eq hv, Run.label, r.point_course _ _ _ eq,
    show r.c.src = 1 from rfl, div_one] at ht
  exact ht

end Realize

end OAI.NumberTheory.Transcendence.MixedTate.PathSpan
