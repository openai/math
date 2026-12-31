module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gale.SweepCanopy

/-!
# Carry strokes by a fixed frame
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gale

open AlgebraicGeometry.Langlands

open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : Nat.Primes} {X : Sheet p} {n : ℕ} {E D : Type}
  (g : Gauge n E (Frame p (K p))) {r P : ℝ} {N : ℕ}

-- Analyticity of the constant product, as in TourMotor.
private lemma left (g : Mer p n E) {a : X.Pt → Mer p n E} (ha : X.Analytic a) :
    X.Analytic fun z => g * a z := by
  have : X.Analytic (fun _ => g) := by
    let f := algebraMap (K p) (Ban (K p) X.A)
    refine ⟨Gauge.map (MF.map p f (fun x => (norm_algebraMap' _ x).le)) g, fun z => ?_⟩
    ext w i j
    change X.eval z (MF.map p f _ ((g w).val i j)) = _
    unfold Sheet.eval
    rw [← MF.map_comp]
    have e : (Ban.eval z).toRingHom.comp f = RingHom.id _ :=
      RingHom.ext fun x => (Ban.eval z).commutes x
    simp only [e, MF.map_id]
  obtain ⟨u,hu⟩ := this
  obtain ⟨v,hv⟩ := ha
  exact ⟨u * v, fun z => by rw [map_mul,hu,hv]⟩

private lemma clean {a : Mer p n E} (h : a.Clean P) :
    (Gauge.map MF.of g * a).Clean P := by
  have hg := Gauge.pole_mf_of g
  exact ⟨hg.zero_balanced.mul h.balanced, by simpa using hg.mul h.pole⟩

section
variable {s : Step n E} {t : StringTag p} {a : Mer p n E}

private lemma renders {x y} (h : s.Renders t a x y) :
    s.Renders t (Gauge.map MF.of g * a) (g • x) (g • y) where
  src := by
    unfold Coset.toMer
    rw [Coset.map_smul, ← Coset.smul_mk, h.src]
  dst := by
    unfold Coset.toMer
    rw [Coset.map_smul, mul_assoc, ← Coset.smul_mk, h.dst]

private lemma twin {b} (h : s.Twin t a b r) :
    s.Twin t (Gauge.map MF.of g * a) (Gauge.map MF.of g * b) r := by
  obtain ⟨e,rfl,h⟩ := h
  exact ⟨e, (mul_assoc ..).symm, h⟩

private lemma voltage :
    s.voltage t (Gauge.map MF.of g * a) = s.voltage t a := by
  have eq : s.Adapts t (Gauge.map MF.of g * a) = s.Adapts t a := by
    funext e
    unfold Step.Adapts
    rw [mul_assoc]
    have hg := Gauge.pole_mf_of g
    exact propext ⟨fun h => by simpa using hg.inv.mul h, fun h => by simpa using hg.mul h⟩
  classical
  exact congrArg (fun A : s.Edge t.mer → Prop => if h : ∃ e, A e then
    -Real.log ‖t.theta (s.lowMinor (Step.Edge.src h.choose))‖ else 0) eq

end

def Stroke.carry (a : Stroke p n E D) : Stroke p n E D where
  step := a.step
  tag := a.tag
  src d := g • a.src d
  dst d := g • a.dst d
  mer d := Gauge.map MF.of g * a.mer d

variable {a : Stroke p n E D}

lemma Stroke.carry_voltage (d : D) :
    (a.carry g).voltage d = a.voltage d :=
  Gale.voltage g

lemma Stroke.Good.carry (h : a.Good P) : (a.carry g).Good P where
  modifies d := by
    obtain ⟨k,hk,hk'⟩ := h.modifies d
    unfold Stroke.carry
    dsimp only
    rw [← hk,← hk']
    exact ⟨g * k, rfl, by rw [mul_assoc]; rfl⟩
  clean d := Gale.clean g (h.clean d)
  renders d := Gale.renders g (h.renders d)

lemma Stroke.Trace.carry {f ξ} (h : a.Trace X P r f ξ) :
    (a.carry g).Trace X P r f ξ := by
  obtain ⟨i,an,hi⟩ := h
  refine ⟨_, left (Gauge.map MF.of g) an, fun z => ?_⟩
  obtain ⟨cl,re,tw,eq⟩ := hi z
  exact ⟨Gale.clean g cl, Gale.renders g re, twin g tw,
    by rw [Gale.voltage,carry_voltage]; exact eq⟩

lemma Walk.carry {x y : D → Lat p n E} {l} (h : Walk x l y) :
    Walk (fun d => g • x d) (l.map (Stroke.carry g)) (fun d => g • y d) := by
  induction l generalizing x with
  | nil => simp only [Walk] at h; subst x; simp [Walk]
  | cons b l ih =>
    obtain ⟨rfl,h⟩ := h
    exact ⟨rfl,ih h⟩

lemma Port.carry {x : X.Pt → Lat p n E} (h : Port X r N x) :
    Port X r N (fun d => g • x d) := by
  obtain ⟨l,len,ok,b,an,w⟩ := h
  refine ⟨l.map (Stroke.carry g), by simpa using len, ?_, fun z => g * b z, ?_, w.carry g⟩
  · rintro _ ha
    obtain ⟨a,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨(ok a hb).1.carry g,left _ (ok a hb).2⟩
  · simp only [map_mul]
    exact left _ an

end OAI.NumberTheory.Langlands.LatticeModifications.Gale
