module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.Echo.Same
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Static

/-!
# Repacking canopies by named legs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale.Canopy
open FieldSetup.Scope.Quake

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q q' : l.Quake} {s t : Bool} {D : Type}
  {x : D → q.String s} {y : D → q'.String t}
  {P r : ℝ} {N : ℕ} {X : Sheet p} {f : X.Pt → D} {ξ : X.Pt → S.clock.Panel → ℝ}

def beam (x : D → q.String s) (i : S.Leg) (m : D → Mer p S.n S.Emb) : Stroke p S.n S.Emb D :=
  ⟨q.shape.step i,q.tag (.inl i),fun d => inlet (x d) i,fun d => outlet (x d) i,m⟩

def ray (c : Canopy x) (i : S.Leg) :=
  beam x i (c.panel (.inl ((q.arr s).legEquiv.symm i)))

lemma face_ray (c : Canopy x) (i) :
    c.face (.inl ((q.arr s).legEquiv.symm i)) = c.ray i := by
  unfold ray beam face
  change Stroke.mk ((q.arr s).profile.word.get _) (q.tag (.inl ((q.arr s).legEquiv _))) _ _ _ = _
  rw [(q.arr s).word_get, (q.arr s).legEquiv.apply_symm_apply]
  rfl

variable {c : Canopy x}

lemma Good.ray (h : c.Good P N) (i) : (c.ray i).Good P :=
  c.face_ray i ▸ h.face _

lemma volt_ray (c : Canopy x) (d i) : c.volt d (.inl i) = (c.ray i).voltage d := by
  rw [← face_ray]; rfl

lemma Accent.ray (h : c.Accent X P r N f ξ) (i) :
    (c.ray i).Trace X P r f (fun z => ξ z (.inl i)) := by
  have hh := h.face (.inl ((q.arr s).legEquiv.symm i))
  rw [face_ray] at hh
  change (c.ray i).Trace _ _ _ _ (fun z => ξ z (.inl ((q.arr s).legEquiv _))) at hh
  rwa [(q.arr s).legEquiv.apply_symm_apply] at hh

lemma repack (c : Canopy x) (m : S.Leg → D → Mer p S.n S.Emb)
    (aux : ∀ d i, (y d).aux i = (x d).aux i)
    (tag : ∀ i, q'.tag (.inr i) = q.tag (.inr i)) (spur) :
    ∃ a : Canopy y,
      (∀ i, a.ray i = beam y i (m i)) ∧
      (∀ i, a.face (.inr i) = c.face (.inr i)) ∧ a.spur = spur ∧ a.port = c.port := by
  let a : Canopy y := {
    panel
      | .inl i => m ((q'.arr t).legEquiv i)
      | .inr i => c.panel (.inr i)
    spur := spur
    port := c.port }
  refine ⟨a, fun i => congrArg (beam y i) (congrArg m (Equiv.apply_symm_apply _ _)),
    fun i => ?_, rfl,rfl⟩
  change Stroke.mk _ (q'.tag (.inr i)) _ (fun d => (y d).aux i) _ = _
  erw [tag, funext (fun d => aux d i)]
  rfl

lemma faces_good (leg : ∀ i, (c.ray i).Good P)
    (aux : ∀ i, (c.face (.inr i)).Good P) : ∀ i, (c.face i).Good P := by
  rintro (i|i)
  · obtain ⟨i,rfl⟩ := (q.arr s).legEquiv.symm.surjective i
    exact face_ray c i ▸ leg i
  · exact aux i

lemma faces_trace (leg : ∀ i, (c.ray i).Trace X P r f (fun z => ξ z (.inl i)))
    (aux : ∀ i, (c.face (.inr i)).Trace X P r f (fun z => ξ z (.inr i))) :
    ∀ i, (c.face i).Trace X P r f (fun z => ξ z ((q.arr s).panelEquiv i)) := by
  rintro (i|i)
  · obtain ⟨i,rfl⟩ := (q.arr s).legEquiv.symm.surjective i
    change (c.face _).Trace X P r f (fun z => ξ z (.inl ((q.arr s).legEquiv _)))
    rw [face_ray,(q.arr s).legEquiv.apply_symm_apply]
    exact leg i
  · exact aux i

lemma exists_accent (leg : ∀ i, ∃ v, (c.ray i).Trace X P r f v)
    (aux : ∀ i, ∃ v, (c.face (.inr i)).Trace X P r f v)
    (spur : ∀ a ∈ c.spur, ∃ v, a.Trace X P r f v)
    (arr : Port X r N (c.port ∘ f)) :
    ∃ ξ, c.Accent X P r N f ξ := by
  choose l hl using leg
  choose a ha using aux
  exact ⟨fun z => Sum.elim (l · z) (a · z), faces_trace hl ha, spur,arr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gale.Canopy

-- Also in TourMotor; repeated to avoid a long-chain import.
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale
open _root_.OAI.NumberTheory.Langlands.Witt
variable {p : Nat.Primes} {X : Sheet p} {n : ℕ} {E : Type}
namespace Sheet

open AlgebraicGeometry.Langlands

lemma Analytic.product {f g : X.Pt → Mer p n E} (h : X.Analytic f) (k : X.Analytic g) :
    X.Analytic fun z => f z * g z := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := k
  exact ⟨a * b, fun z => by simp [ha, hb]⟩

lemma constMic (g : Mer p n E) : X.Analytic (fun _ => g) := by
  let f := algebraMap (K p) (Ban (K p) X.A)
  refine ⟨Gauge.map (MF.map p f (fun x => (norm_algebraMap' _ x).le)) g, fun z => ?_⟩
  ext w i j
  change X.eval z (MF.map p f _ ((g w).val i j)) = _
  unfold eval
  rw [← MF.map_comp]
  have e : (Ban.eval z).toRingHom.comp f = RingHom.id _ := RingHom.ext fun x => (Ban.eval z).commutes x
  simp only [e, MF.map_id]

lemma Analytic.invMic {f : X.Pt → Mer p n E} (h : X.Analytic f) :
    X.Analytic fun z => (f z)⁻¹ := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a⁻¹, fun z => by simp [ha]⟩

end Sheet
end OAI.NumberTheory.Langlands.LatticeModifications.Gale

end

/-!
# Shunting across an exchange, with voltage

Meromorphic swap on both reference frames and trace witnesses.
The voltage changes identically on reference and arc (the four
corners are fixed at each sheet point), hence same accent vector.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale.Transit
open FieldSetup.Scope.Quake Canopy Exchange

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q q' : l.Quake} {s t : Bool} {D : Type}
  {x : D → q.String s} {y : D → q'.String t}
  {P r : ℝ} {N : ℕ} {X : Sheet p} {f : X.Pt → D} {ξ : X.Pt → S.clock.Panel → ℝ}

def lines (x : D → q.Pair) (s : Bool) := fun d => (x d).string s

def delta (x : D → q.Pair) (s : Bool) (d : D) (i) :=
  q.vchg (x d) i * (if s then -1 else 1)

/-- A ray over the new canopy with the transfer properties. We don't
scale r here. -/
structure Loaded (x : D → q.Pair) (c : Canopy (lines x s)) (P Q : ℝ) (k : S.Leg)
    (a : Stroke p S.n S.Emb D) : Prop where
  good : a.Good Q
  volt d : a.voltage d = (c.ray k).voltage d + delta x s d (.inl k)
  trace {X : Sheet p} {r : ℝ} {N : ℕ} {f : X.Pt → D} {ξ : X.Pt → S.clock.Panel → ℝ} : c.Accent X P r N f ξ → a.Trace X Q r f (fun z => ξ z (.inl k))

variable [SwapAPI] {u : ℝ} (h : q.Toll u)
  (x : D → q.Pair) {c : Canopy (lines x s)} (hc : c.Good P N)
  {i j : S.Leg} (hf : Flip (q.arr s) (q.arr (!s)) i j)

include h hf

private def Rend (x : q.Pair) (s : Bool) (i : S.Leg) (m : Mer p S.n S.Emb) :=
  (q.shape.step i).Renders (q.tag (.inl i)) m
    (inlet (x.string s) i) (outlet (x.string s) i)

private def volt (q : l.Quake) (i : S.Leg) (m : Mer p S.n S.Emb) :=
  (q.shape.step i).voltage (q.tag (.inl i)) m

private lemma render {M} (hm : SwapMap.Good M (q.shape.step i) (q.shape.step j)
    (q.tag (.inl i)) (q.tag (.inl j)) u) {d m n}
    (hi : Rend (x d) s i m) (hj : Rend (x d) s j n) :
    (Rend (x d) (!s) i (M.second m n) ∧
      volt q i (M.second m n) = volt q i m + delta x s d (.inl i)) ∧
    (Rend (x d) (!s) j (M.first m n) ∧
      volt q j (M.first m n) = volt q j n + delta x s d (.inl j)) := by
  obtain ⟨_,hw⟩ := (x d).exists_wr hf
  rw [Rend, Pair.corner_src _ hf] at hj
  obtain ⟨r₁,r₂,e₁,e₂⟩ := hm.wraps hw hi hj
  rw [Rend,Rend,Pair.corner_dst _ hf,Pair.corner_last _ hf,Pair.corner_first _ hf]
  refine ⟨⟨r₂, ?_⟩, r₁, ?_⟩
  · rw [delta,h.signed_flip _ hf hw,vfig,ite_eq_right (by simpa using hf.ne),ite_eq_left rfl]
    exact e₂.trans (sub_eq_add_neg ..)
  · rw [delta,h.signed_flip _ hf hw,vfig,ite_eq_left rfl]; exact e₁

include hc

private lemma legs {Q : ℝ} (hq : 3 * P + 2 * u ≤ Q) (hp : P ≤ Q) (k) :
    ∃ m, Loaded x c P Q k (beam (lines x (!s)) k m) := by
  have go (hki : k ≠ i) (hkj : k ≠ j) :
      Loaded x c P Q k (beam (lines x (!s)) k (c.ray k).mer) := by
    have he : beam (lines x (!s)) k (c.ray k).mer = c.ray k := by
      unfold beam ray
      have ha (d) : inlet ((x d).string (!s)) k = inlet ((x d).string s) k :=
        ((x d).lat_eq (hf.inbound hki hkj)).symm
      have hb (d) : outlet ((x d).string (!s)) k = outlet ((x d).string s) k :=
        ((x d).lat_eq (hf.outbound hki hkj)).symm
      unfold lines
      rw [funext ha, funext hb]
      rfl
    rw [he]
    refine ⟨(hc.ray k).mono hp, fun d => ?_,fun a => (a.ray k).mono hp le_rfl⟩
    obtain ⟨_,hw⟩ := (x d).exists_wr hf
    simp [delta,h.signed_flip _ hf hw,vfig,hki,hkj]
  by_cases hk : k = i ∨ k = j
  swap
  · exact ⟨_,go (not_or.mp hk).1 (not_or.mp hk).2⟩

  obtain ⟨_,sep,rate⟩ := h.separates hf
  obtain ⟨M,hm⟩ := SwapAPI.good (q.shape.step i) (q.shape.step j) sep rate
  let m (d) := (c.ray i).mer d
  let n (d) := (c.ray j).mer d
  let b := beam (lines x (!s)) i (fun d => M.second (m d) (n d))
  let a := beam (lines x (!s)) j (fun d => M.first (m d) (n d))
  have hi (d) : Rend (x d) s i (m d) := (hc.ray i).renders d
  have hj (d) : Rend (x d) s j (n d) := (hc.ray j).renders d
  have g d := render h x hf hm (hi d) (hj d)
  have cl d := hm.clean ((hc.ray i).clean d) ((hc.ray j).clean d)
  have gb : b.Good (3 * P + 2 * u) :=
    ⟨fun _ => leg_modifies .., fun d => (cl d).2, fun d => (g d).1.1⟩
  have ga : a.Good (3 * P + 2 * u) :=
    ⟨fun _ => leg_modifies .., fun d => (cl d).1, fun d => (g d).2.1⟩
  have vb d : b.voltage d = (c.ray i).voltage d + delta x s d (.inl i) := (g d).1.2
  have va d : a.voltage d = (c.ray j).voltage d + delta x s d (.inl j) := (g d).2.2
  have tr {X r N f ξ} (hx : c.Accent X P r N f ξ) :
      b.Trace X (3 * P + 2 * u) r f (fun z => ξ z (.inl i)) ∧
      a.Trace X (3 * P + 2 * u) r f (fun z => ξ z (.inl j)) := by
    obtain ⟨v,av,hv⟩ := hx.ray i
    obtain ⟨w,aw,hw⟩ := hx.ray j
    have g' z := render h x hf hm (d := f z) (hv z).2.1 (hw z).2.1
    have cl' z := hm.clean (hv z).1 (hw z).1
    have hj' d := hj d
    simp only [Rend,Pair.corner_src _ hf] at hj'
    have tw z := hm.twin (hi (f z)) (hj' (f z)) (hv z).2.2.1 (hw z).2.2.1
    constructor
    · refine ⟨_, ((((aw.product (Sheet.constMic M.back)).product aw.invMic).product av).product
        (Sheet.constMic M.left)), fun z => ⟨(cl' z).2,(g' z).1.1,(tw z).2, (g' z).1.2.trans ?_⟩⟩
      rw [vb,add_right_comm ((c.ray i).voltage _)]
      exact congrArg (· + _) (hv z).2.2.2
    · refine ⟨_, ((((av.product (Sheet.constMic M.front)).product av.invMic).product aw).product
        (Sheet.constMic M.right)), fun z => ⟨(cl' z).1,(g' z).2.1,(tw z).1, (g' z).2.2.trans ?_⟩⟩
      rw [va,add_right_comm ((c.ray j).voltage _)]
      exact congrArg (· + _) (hw z).2.2.2
  rcases hk with h | h
  · subst k; exact ⟨_, gb.mono hq, vb, fun hx => (tr hx).1.mono hq le_rfl⟩
  · subst k; exact ⟨_, ga.mono hq, va, fun hx => (tr hx).2.mono hq le_rfl⟩

omit hc

private lemma relay_flip :
    Relay (lines x s) (lines x (!s)) 5 u (delta x s) := by
  intro P hp N c hc
  let Q : ℝ := (5:ℕ) * max P u
  have ge : P ≤ Q := (le_max_left ..).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  have g : 3 * P + 2 * u ≤ Q := by
    unfold Q; push_cast
    linarith [le_max_left P u, le_max_right P u]
  choose m hm using legs h x hc hf g ge
  obtain ⟨a,ray,aux,spur,port⟩ := c.repack (y := lines x (!s)) m
    (fun d i => ((x d).aux_eq s i).symm) (fun _ => rfl) c.spur
  have hm' k : Loaded x c P Q k (a.ray k) := (ray k).symm ▸ hm k
  refine ⟨a,⟨faces_good (fun i => (hm' i).good) (fun i => ?_), ?_,?_,?_⟩,?_,?_⟩
  · rw [aux]
    exact (hc.face _).mono ge
  · rw [spur]
    exact fun b hb => (hc.spur b hb).mono ge
  · rw [spur,port]
    have eq d : ((x d).string (!s)).lat (Fin.last _) = ((x d).string s).lat (Fin.last _) :=
      ((x d).lat_eq (meets_last ..)).symm
    unfold lines
    -- unfolding also indexes c; use congrArg
    exact (congrArg (fun z => Walk z c.spur c.port) (funext eq)).mpr hc.walk
  · rw [spur]; exact hc.bound.trans (Nat.le_add_right ..)
  · funext d k
    rw [Pi.add_apply,Pi.add_apply]
    cases k with
    | inl k => rw [volt_ray,volt_ray]; exact (hm' k).volt _
    | inr k =>
      change (a.face (.inr k)).voltage d = _
      erw [aux,delta,(h.atVoltage _).aux,zero_mul,add_zero]
      rfl
  intro X r hr N' f ξ hx
  refine Accent.mono (P := Q) ?_ le_rfl (le_mul_of_one_le_left hr.1 (by norm_num)) le_rfl
  refine ⟨faces_trace (fun i => (hm' i).trace hx) (fun i => ?_), ?_, ?_⟩
  · rw [aux]; exact (hx.face (.inr i)).mono ge le_rfl
  · rw [spur]
    exact fun b hb => (hx.spur b hb).imp (fun _ t => t.mono ge le_rfl)
  · rw [port]; exact hx.arrival

omit hf

lemma relay :
    Relay (lines x s) (lines x (!s)) 5 u (delta x s) := by
  rcases h.2 with o | ⟨i,j,hf,-⟩
  · have : delta x s = 0 := by
      funext d k
      rw [delta,vchg_of_ordinary _ _ o,Pi.zero_apply,zero_mul]; rfl
    rw [this]
    exact ((Echo.ordinary o x s (!s)).relay u).mono (by decide) le_rfl
  change Flip (q.arr false) (q.arr true) i j at hf
  cases s
  · exact relay_flip h x hf
  · exact relay_flip h x hf.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Gale.Transit
