module

public import OAI.NumberTheory.Transcendence.MumfordTate.JLift.Potential

/-!
# Rationality of the canonical inertia lift
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.JLift

open J Groups
open Matrix hiding mul_inv_rev

local notation "gm" => GeneralLinearGroup.map

variable {n : Type} [DecidableEq n] [Fintype n] {G : Model n} {c : Cover G}

open Deep Arith.Local J.Tame

variable {p : Nat.Primes} {K : IntermediateField ℚ ℂ}
  {ρ : GK K →* GL n ℚ_[p]} {μ' : Cochar (Fin c.m) qbar}

local notation "incQ" => (algebraMap ℚ_[p] (Qpbar p))
local notation "incD" => (algebraMap ℚ_[p] (BD p))
local notation "incB" => (algebraMap (Qpbar p) (BD p))

open Topology Filter

lemma rational_phi (fix : BCFixed) {x : Qpbar p} {a : BC p}
    (e : incB x = a) (h : BC.φ a = a) : x ∈ Set.range incQ := by
  have hx : x ∈ unram p :=
    NoRam.cris fix x (by rw [e]; exact mem_fracB a.prop)
  obtain ⟨g,hg⟩ := exists_geoFrob (p := p)
  let y : unram p := ⟨x,hx⟩
  have hy : a = BC.unram p y := Subtype.ext (by rw [BC.coe_unram,← e]; rfl)
  rw [hy, BC.φ_unram hg] at h
  let H := MulAction.stabilizer (GQp p) x
  have gc : g⁻¹ ∈ H :=
    show g⁻¹ • x = x from congrArg Subtype.val ((BC.unram p).injective h)
  have cl : IsClosed (H : Set (GQp p)) := isClosed_eq
    (continuous_id.smul continuous_const) continuous_const
  apply (InfiniteGalois.mem_bot_iff_fixed x).mpr
  intro σ
  suffices σ ∈ H from this
  apply closure_minimal _ cl (unram_factor_dense hg σ)
  rintro _ ⟨n,i,hi,rfl⟩
  exact H.mul_mem (H.pow_mem (H.inv_mem_iff.mp gc) n) ((mem_unram p).mp hx i hi)

local notation "B" => (BC p)
local notation "inc" => (AlgHom.toRingHom (Subalgebra.val (BC p)))
local notation "rat" => (algebraMap ℚ_[p] B)
local notation "phi" => gm (AlgHom.toRingHom (BC.φ (p := (p : ℕ))))

abbrev ac (g : GQp p) : GL n B →* GL n B := gm (BC.act g).toRingHom

lemma rational_phi_GL (fix : BCFixed) {x : GL n (Qpbar p)} {a : GL n B}
    (e : gm incB x = gm inc a) (h : phi a = a) :
    x ∈ (gm incQ).range := by
  apply exists_GL_map _ (incQ).injective
  intro i
  replace e := congrArg glEntries e
  replace h := congrArg glEntries h
  rw [glEntries_map,glEntries_map] at e
  rw [glEntries_map] at h
  exact rational_phi fix (congrFun e i) (congrFun h i)

lemma ac_inertia_fixed (fix : BCFixed) {H : Subgroup (GQp p)}
    (ho : IsOpen (H : Set (GQp p))) {x : GL n B}
    (hx : ∀ h : H, ac h.val x = x)
    {g} (hg : g ∈ inertia p) : ac g x = x := by
  refine Units.ext (Matrix.ext fun i j => Subtype.ext ?_)
  change (BC.act g (x.val i j) : BD p) = _
  rw [BC.coe_act]
  obtain ⟨a,ha,-,e⟩ := (ConstRegular.cris fix).fixed ho (x.val i j).prop
    (fun h => (BC.coe_act h.val _).symm.trans $ congrArg (fun y : GL n B => (y.val i j : BD p)) (hx h))
  rw [← e, BD.act_alg, (mem_unram p).mp ha g hg]

lemma ac_inc (g : GQp p) (x : GL n B) :
    gm inc (ac g x) = glAct g (gm inc x) :=
  Units.ext (Matrix.ext fun _ _ => BC.coe_act g _)

lemma phi_cocycle (g : GQp p) (x : GL n B) :
    phi (x * (ac g x)⁻¹) = x * (ac g x)⁻¹ ↔
    ac g (x⁻¹ * phi x) = x⁻¹ * phi x := by
  have comm : ac g (phi x) = phi (ac g x) :=
    Units.ext (Matrix.ext fun _ _ => (BC.φ_act g _).symm)
  rw [map_mul,map_inv,map_mul,map_inv,comm,
    mul_inv_eq_iff_eq_mul,mul_assoc,← inv_mul_eq_iff_eq_mul,eq_comm]

lemma phi_cocycle_inertia (fix : BCFixed) {H : Subgroup (GQp p)}
    (ho : IsOpen (H : Set (GQp p))) {x : GL n B}
    (hx : ∀ h : H, x * (ac h.val x)⁻¹ ∈ (gm rat).range)
    {g} (hg : g ∈ inertia p) :
    phi (x * (ac g x)⁻¹) = x * (ac g x)⁻¹ := by
  rw [phi_cocycle]
  refine ac_inertia_fixed fix ho (fun h => ?_) hg
  obtain ⟨y,e⟩ := hx h
  rw [← phi_cocycle, ← e]
  exact Units.ext (Matrix.ext fun _ _ => BC.φ.commutes _)

namespace LiftPackage

variable [NumberField K] (W : LiftPackage c ρ μ')
  (ι : qbar →+* Qpbar p)

theorem rational_inertia (fix : BCFixed) (bc : GLIn (BC p) (W.X ι))
    (g : localGal K ι) (hg : g.val ∈ inertia p) :
    W.s ι g ∈ (gm incQ).range := by
  obtain ⟨x,hx⟩ := bc.range
  have eq (g : localGal K ι) :
      gm incB (W.s ι g) = gm inc (x * (ac g.val x)⁻¹) := by
    rw [map_s,sD,map_mul,map_inv,ac_inc,hx]
  obtain ⟨H,le,o,h⟩ := shrink ι (W.eventually_rational ι)
  refine rational_phi_GL fix (eq g) (phi_cocycle_inertia fix o (fun σ => ?_) hg)
  obtain ⟨y,hy⟩ := h σ
  refine ⟨y, GLmap_injective inc Subtype.val_injective ?_⟩
  have e : gm inc (gm rat y) = gm incD y :=
    Units.ext (Matrix.ext fun _ _ => (BC p).val.commutes _)
  rw [e, ← incB_incQ, hy, eq, Subgroup.coe_inclusion]

abbrev ig (g : localInertia K ι) : localGal K ι := ⟨g.val,g.prop.2⟩

theorem compatible (fix : BCFixed) (bc : ∀ ι, GLIn (BC p) (W.X ι)) :
    ∃ f, Compatible c ρ f ∧ ∀ ι g, gm incQ (f ι g) = W.s ι (ig ι g) := by
  choose f cts lift using fun ι => W.rational_lift ι (H := localInertia K ι) inf_le_right
    (fun g => W.rational_inertia ι fix (bc ι) (ig ι g) g.prop.1)
  change ∀ ι g, gm incQ (f ι g) = W.s ι (ig ι g) at lift
  have mem ι g := (c.H.map_mem_iff _ (incQ).injective).mp
    ((lift ι g).symm ▸ (W.s_fiber ι (ig ι g)).1)
  refine ⟨f, ⟨cts, mem, fun ι g => GLmap_injective _ (incQ).injective ?_, ?_⟩, lift⟩
  · rw [← W.homQ.q_map _ (mem ι g), lift, (W.s_fiber ι _).2]
  · have ld ι g : gm incD (f ι g) = W.sD ι (ig ι g) := by
      rw [← incB_incQ, lift, map_s]
    intro ι ι' h σ x hx g g' e q eq
    have := W.equivariant_sD h σ e ⟨hx,q⟩ (ig ι g) (ig ι' g') eq
    rw [← ld, ← ld, glAct_rat, ← map_inv, ← map_mul, ← map_mul] at this
    exact GLmap_injective _ (incD).injective this

theorem crystalline (fix : BCFixed) (bc : GLIn (BC p) (W.X ι))
    {r} (hr : GlobalLift c ρ r)
    (agree : ∀ g : localGal K ι, g.val ∈ inertia p →
      gm incQ (r (resK K ι g)) = W.s ι g) :
    PeriodProperty c.H (BC p) (r.comp (resK K ι)) := by
  let H := ((gm incQ).comp (r.comp (resK K ι))).eqLocus (W.s ι)
  let U := H.map (localGal K ι).subtype
  have h := H.isOpen_of_mem_nhds (W.eventually_agree ι hr)
  have o : IsOpen (U : Set (GQp p)) := (isOpen_localGal K ι).isOpenMap_subtype_val _ h
  refine of_unram_period (.cris fix) .cris (fun _ => hr.mem _) o (Subgroup.map_subtype_le H)
    (fun g hg => ⟨⟨g,hg.1⟩,agree _ hg.2,rfl⟩)
    (of_group_period (fun _ => hr.mem _) (W.mem _) bc (fun g => ?_))
  let g' := Subgroup.inclusion (Subgroup.map_subtype_le H) g
  have m : g' ∈ H := by
    obtain ⟨x,m,e⟩ := g.prop
    exact (show x = g' from Subtype.ext e) ▸ m
  exact W.period_of_agree ι g' m

include W

theorem good_of_package (fix : BCFixed) {N L : ℕ}
    (bc : ∀ ι, GLIn (BC p) (W.X ι))
    (sc : ∀ ι, Scaled (BD.jetInt p L) (BD.t (W.e ι) ^ N) (W.X ι)) :
    GoodLift c μ' ρ N L := by
  obtain ⟨f,hf,lift⟩ := W.compatible fix bc
  refine fun _ => ⟨f,hf,fun r hr m => ?_⟩
  have agree ι (g : localGal K ι) (hg : g.val ∈ inertia p) :
      gm incQ (r (resK K ι g)) = W.s ι g := by
    let gi : localInertia K ι := ⟨g.val,hg,g.prop⟩
    have e : r (resK K ι g) = f ι gi := m ι gi
    rw [e,lift]
  refine ⟨fun ι => W.crystalline ι fix (bc ι) hr (agree ι), fun ι =>
    ⟨W.e ι, (W.X ι)⁻¹, W.homD.source.inv_mem (W.mem _), (sc ι).inv, ?_, ?_⟩⟩
  · have := (gm (BD.inc p).toRingHom).range.inv_mem (W.pos ι)
    rwa [mul_inv_rev,map_inv,inv_inv] at this
  · intro g hg
    rw [map_inv]
    exact (inv_mul_eq_iff_eq_mul.mpr (eq_mul_inv_iff_mul_eq.mpr
      (W.period_of_agree ι g (agree ι g hg)))).symm

end LiftPackage

end OAI.NumberTheory.Transcendence.MumfordTate.JLift
