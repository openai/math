module
public import OAI.NumberTheory.RankCircuits.Hearth.Mean
public import OAI.NumberTheory.RankCircuits.Dynamo.Reach
public import OAI.NumberTheory.RankCircuits.Flags.Prox

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Igneous Growth ScaleSeq Hearth Arena Dynamo
set_option synthInstance.maxSize 4096

variable {A : Arena topS} {E : EC.Env} {V : A.Obj} [A.BoxCompact]

variable (D : Instrument E V)

/-- The gate rule. -/
def Play (p : Permit) : Rule V.Pt :=
  fun w X Y => ∃ d, p.Allows d ∧ Y = (D.cost d).prox w X

/-- Reachable from `S` by programs with permitted tags. -/
def Trail (p : Permit) (S Y : V.Pt) : Prop :=
  ∃ c : ℝˢ, c ≺ Q 460 ∧ Reach (D.Play p) S c Y

/-- Gate with reachable inputs. -/
structure Charged (p : Permit) (S : V.Pt) (d : Tag)
    (w : Weights) (X : Pin → V.Pt) (Y : V.Pt) : Prop where
  allows : p.Allows d
  input (i) : D.Trail p S (X i)
  eq : Y = (D.cost d).prox w X

/-- Output of a `Charged` gate. -/
def Fired (p : Permit) (S : V.Pt) (d : Tag) (Y : V.Pt) : Prop :=
  ∃ w X, D.Charged p S d w X Y

variable {D} {p q : Permit} {d : Tag} {w : Weights} {S Y Z : V.Pt} {X : Pin → V.Pt}

theorem Trail.self (D : Instrument E V) (p S) : D.Trail p S S :=
  ⟨0,by trop,.self ..⟩

theorem Trail.trans (h : D.Trail p S Y) (h' : D.Trail p Y Z) : D.Trail p S Z := by
  obtain ⟨a,_,ha⟩ := h
  obtain ⟨b,_,hb⟩ := h'
  exact ⟨a+b,by trop,ha.trans hb⟩

theorem Trail.mono (h : D.Trail p S Y) (e : p ≤ q) : D.Trail q S Y := by
  obtain ⟨c,m,h⟩ := h
  refine ⟨c,m,h.weaken ?_⟩
  rintro _ _ _ ⟨d,a,r⟩; exact ⟨d,a.mono e,r⟩

theorem Charged.output (h : D.Charged p S d w X Y) : D.Trail p S Y := by
  obtain ⟨a,_,ha⟩ := h.input .a
  obtain ⟨b,_,hb⟩ := h.input .b
  obtain ⟨c,_,hc⟩ := h.input .c
  refine ⟨max a (max b c)+1,by trop,Reach.gate (w:=w) (u:=X) ?_ ⟨d,h.allows,h.eq⟩⟩
  intro i; cases i
  · exact ha.mono (by trop)
  · exact hb.mono (by trop)
  · exact hc.mono (by trop)

theorem Trail.prox (w : Weights) (ha : p.Allows d) (h : ∀ i, D.Trail p S (X i)) :
    D.Trail p S ((D.cost d).prox w X) :=
  Charged.output ⟨ha,h,rfl⟩

theorem Charged.ok (h : D.Charged p S d w X Y) : d.OK := h.allows.ok

theorem Charged.gap (h : D.Charged p S d w X Y) (Z) :
    D.cost d Y + fid w X Y + Y.d Z ^ 2/2 ≤ D.cost d Z + fid w X Z := by
  rw [h.eq]; exact Loss.gap ..

theorem Charged.mono (h : D.Charged p S d w X Y) (e : p ≤ q) :
    D.Charged q S d w X Y :=
  ⟨h.allows.mono e,fun i => (h.input i).mono e,h.eq⟩

theorem Charged.fired (h : D.Charged p S d w X Y) : D.Fired p S d Y :=
  ⟨w,X,h⟩

theorem Fired.output (h : D.Fired p S d Y) : D.Trail p S Y := by
  obtain ⟨_,_,h⟩ := h; exact h.output

theorem Fired.allows (h : D.Fired p S d Y) : p.Allows d := by
  obtain ⟨_,_,h⟩ := h; exact h.allows

theorem Fired.ok (h : D.Fired p S d Y) : d.OK := h.allows.ok

theorem Fired.mono (h : D.Fired p S d Y) (e : p ≤ q) : D.Fired q S d Y := by
  obtain ⟨_,_,h⟩ := h; exact (h.mono e).fired

namespace Trail

/-- Subharmonic induction along tag programs, with error. -/
theorem bound {g : Scale} (h : D.Trail p S Y) (m : g.Mod (Q 460))
    (f : V.Pt → g.R) (lf : Legal (fun Z : Subtype (D.Trail p S) => f Z.val))
    {ε : g.R} (he : 0 ≤ ε)
    (step : ∀ d w X Z, D.Charged p S d w X Z →
      f Z ≤ w.E (fun i => f (X i)) + ε) :
    f Y ≤ f S + g.res (Q 460) * ε := by
  have sub : Subharmonic (D.Play p) (D.Trail p S) f ε := by
    refine ⟨lf,he,?_⟩
    rintro w X Z hX _ ⟨d,a,e⟩
    exact step d w X Z ⟨a,hX,e⟩
  obtain ⟨c,pay,h⟩ := h
  have b := h.bound (by trop)
    (sub.restrict fun _ hz => ⟨c,pay,hz⟩)
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by rtrop) he))

/-- Subharmonic induction. -/
theorem principle {g : Scale} (h : D.Trail p S Y) (m : g.Mod (Q 460))
    (f : V.Pt → g.R) (lf : Legal (fun Z : Subtype (D.Trail p S) => f Z.val))
    (step : ∀ d w X Z, D.Charged p S d w X Z →
      f Z ≤ w.E (fun i => f (X i))) :
    f Y ≤ f S := by
  simpa only [mul_zero, add_zero] using
    h.bound m f lf (ε:=0) le_rfl (by simpa)

theorem box (h : D.Trail p S Y) {b} (hb : S.box b) : Y.box b := by
  have l := h.principle (by trop) (fun Z => (V.const (-b)).owe Z 0) (by legal)
    (by
      intro d w X Z hz
      rw [hz.eq]
      simpa using ((D.cost d).stable w).owe (fun _ => V.const (-b)) X 0)
  have r := h.principle (by trop) (fun Z => Z.owe (V.const b) 0) (by legal)
    (by
      intro d w X Z hz
      rw [hz.eq]
      simpa using ((D.cost d).stable w).owe X (fun _ => V.const b) 0)
  have e (X Z : V.Pt) : X.owe Z 0 ≤ 0 ↔ X ≤ Z := by
    rw [(X.owe_nonneg Z 0).ge_iff_eq,eq_comm, Pt.owe_eq_zero, Pt.shift_zero]
  exact ⟨(e ..).mp (l.trans ((e ..).mpr hb.1)),(e ..).mp (r.trans ((e ..).mpr hb.2))⟩

theorem d_to (h : D.Trail p S Y) (zero : ∀ d, p.Allows d → D.cost d Z = 0) :
    Y.d Z ≤ S.d Z := by
  refine h.principle (by trop) (fun X => X.d Z) (by legal) ?_
  intro d w X U hu; rw [hu.eq]
  have e : (D.cost d).prox w (fun _ => Z) = Z := by
    apply Loss.prox_eq
    generalize (D.cost d).prox .. = M
    rw [zero d hu.allows]
    unfold fid; rw [Weights.E_const,Weights.E_const,Pt.d_self]
    cash [(D.cost d).nonneg M]
  simpa only [e] using ((D.cost d).stable w).d X (fun _ => Z)

theorem d_aut (h : D.Trail p S Y) (i : V.Aut)
    (e : ∀ d, p.Allows d → ∀ X, D.cost d (i X) = D.cost d X) :
    Y.d (i Y) ≤ S.d (i S) := by
  refine h.principle (by trop) (fun X => X.d (i X)) (by legal) ?_
  intro d w X Z hz; rw [hz.eq,Loss.commute (e:=e d hz.allows)]
  exact ((D.cost d).stable w).d _ _


theorem aut (h : D.Trail p S Y) (i : V.Aut)
    (e : ∀ d, p.Allows d → ∀ X, D.cost d (i X) = D.cost d X)
    (s : i S = S) : i Y = Y := by
  have b := h.d_aut i e
  rw [s,Pt.d_self] at b
  exact ((Pt.d_eq_zero ..).mp (b.antisymm (Pt.d_nonneg ..))).symm

theorem pair (h : D.Trail p S Y)
    (zero : ∀ d, p.Allows d → ∀ t : topS.R, D.cost d (t • Z) = 0) :
    S.pair Z ≤ Y.pair Z := by
  by_contra! e
  obtain ⟨t,ht,g⟩ : ∃ t : topS.R, 0 ≤ t ∧ S.norm^2 < t * (S.pair Z - Y.pair Z) := by
    exact ⟨(1+S.norm^2)/(S.pair Z - Y.pair Z), by cash, by cash⟩
  have b := pow_le_pow_left₀ (Pt.d_nonneg ..) (h.d_to (fun d a => zero d a t)) 2
  simp only [Pt.d_sq,Pt.pair_smul,max_eq_left ht] at b
  cash

theorem seg_res (h : D.Trail p S Y) (h' : D.Trail p S Z)
    {a} (ha : 0 ≤ a ∧ a ≤ 1) : D.Trail p S (Y.seg Z (topS.res a)) := by
  have t := Trail.prox (Weights.two a ha) p.allows_idle (X := triple Y Z Y)
    (fun i => by cases i; exact h; exact h'; exact h)
  rw [D.cost_idle,Loss.zero_two] at t
  exact t

theorem seg (h : D.Trail p S Y) (h' : D.Trail p S Z)
    {a} (ha : 0 ≤ a ∧ a ≤ 1) : D.Trail p S (Y.seg Z a) := by
  have e : topS.res (min (max a.val 0) 1) = a := by
    rw [Scale.res_min (by rtrop) (by rtrop), Scale.res_max (by rtrop) (by rtrop)]
    simp [max_eq_left ha.1,min_eq_left ha.2]
  rw [← e]; exact h.seg_res h' (by constructor <;> trop)

end Trail
end OAI.NumberTheory.RankCircuits.Harp.Instrument
