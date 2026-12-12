module

public import OAI.NumberTheory.Transcendence.Modularity.Seed.Types
public import OAI.NumberTheory.Transcendence.Modularity.Seed.Splice
public import OAI.NumberTheory.Transcendence.Modularity.Volume.Diamond
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgSpec
import OAI.NumberTheory.Transcendence.Modularity.Aut.TwistZero
import OAI.NumberTheory.Transcendence.Modularity.Galois.AbsIrr
import Mathlib.NumberTheory.Padics.Hensel

/-!
# Local conditions in seeding

* `Edge`: probe paired with a compatible Galois condition (a probe edge to
  a `Setup` type). This includes compatibility not just with weight-two
  attachment but with weighted packets. `Based` asks for such an edge whose
  condition also contains our target.
* `Ready`: a probe based or ready to be raised to one that is.
* `Launch`: ready or Iwahori to be lowered to a ready spherical probe.

Field `Domains` of the DAG supplies good local deformation rings.
This file uses the local-global compatibilities to provide the edges,
and proves the local `Launch` lemma for a spliced seed.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Seed
open Arith Arith.Local Filter Topology IsLocalRing
open Nat (Primes)

variable {p q : Primes}

structure Edge (ρ : Res p) (t : Probe q) (B : RepO p q → Prop) : Prop where
  domain : Def.GoodAt ρ q B
  compat {e : Entry} {r : GR GQ (OBar p)} : e.Attached ρ r → t.Hits p e →
    B (r.loc q) ∧ (p.val = 2 → Clean (r.loc q))

def Based (x : GR GQ ℤ_[p]) (t : Probe q) : Prop :=
  ∃ B, Edge x.reduce t B ∧ B (up (x.loc q))

def Ready (x : GR GQ ℤ_[p]) (t : Probe q) : Prop :=
  Based x t ∨
  (t = .sph ∧ ∃ a : ℤ, a ^ 2 = 1 ∧
    x.reduce.tr (FrobQ q) = (q.val + 1 : ZMod p) * a ∧
    Based x (Probe.st (q := q) a))

def Launch (x : GR GQ ℤ_[p]) (t : Probe q) : Prop :=
  Ready x t ∨ (t = .iw ∧ p.val ≠ 2 ∧ (x.reduce.loc q).Unram ∧
    Ready x (Probe.sph (q := q)))

variable {ρ : Res p} {e : Entry} {r : GR GQ (OBar p)}
variable {x : GR GQ ℤ_[p]} {a : Primes → ℤ}

lemma edge_sph [Packets] [Domains] (ρ : Res p) (ne : q ≠ p) :
    Edge ρ (Probe.sph (q := q)) GR.Unram :=
  ⟨Domains.unram ρ, fun hr he ↦
    let h := hr.unram ne ((Probe.sph_hits _).mp he)
    ⟨h, fun _ ↦ clean_unram h⟩⟩

lemma based_sph [Packets] [Domains] (ne : q ≠ p) (h : (x.loc q).Unram) :
    Based x (Probe.sph (q := q)) :=
  ⟨_, edge_sph _ ne, h.map _⟩

lemma Ready.edge [Packets] [Domains] {t : Probe q} (h : Ready x t) (ne : q ≠ p) :
    ∃ B, Edge x.reduce t B := by
  rcases h with ⟨_, he, _⟩|⟨rfl, _⟩
  · exact ⟨_, he⟩
  · exact ⟨_, edge_sph _ ne⟩

open GLq

lemma cofinite_based [Packets] [Domains] (hx : Normal x a) :
    ∀ᶠ q : Primes in cofinite, Based x (Probe.sph (q := q)) := by
  filter_upwards [hx.unram, eventually_cofinite_ne p] with q h ne using based_sph ne h

lemma reduce_loc (hr : e.Attached ρ r) (q : Primes) :
    (r.loc q).reduceBar = ρ.toBar.loc q := by rw [← hr.reduce]; rfl

lemma not_unram_bar (hu : ¬(ρ.loc q).Unram) : ¬(ρ.toBar.loc q).Unram :=
  fun h ↦ hu fun g hg ↦
    gl_inj (algebraMap (ZMod p) (kBar p)).injective (by rw [map_one]; exact h g hg)

lemma not_unram_up (hu : ¬(x.loc q).Unram) : ¬(up (x.loc q)).Unram :=
  fun h ↦ hu fun g hg ↦
    gl_inj (FaithfulSMul.algebraMap_injective ℤ_[p] (OBar p))
      (by rw [map_one]; exact h g hg)

lemma unram_of_good (ne : q ≠ p) (hr : e.Attached ρ r) (hg : e.Good q) :
    (ρ.loc q).Unram := by
  by_contra hu
  apply not_unram_bar hu
  rw [← reduce_loc hr]
  exact (hr.unram ne hg).map _

lemma uq_eq (q : Primes) : uq q = unitIn q :=
  MonoidHom.ext fun _ ↦ Units.ext (by rw [val_uq, val_unitIn])

lemma art_uq_mem (u : ℤ_[q]ˣ) : art q (uq q u) ∈ inertia q := by
  rw [uq_eq]; exact art_unit_mem _

lemma inertia_art {g : GQp q} (hg : g ∈ inertia q) :
    IsArt q (uq q ((cyc q g)⁻¹)) g :=
  (isArt_iff_exists ..).mpr ⟨0, g, hg, by simp, by rw [zpow_zero, one_mul, uq_eq]⟩

lemma prime_art (q : Primes) : IsArt q (πq q) (Frob q) := by
  rw [show πq q = primeElt q from Units.ext (by simp)]
  exact isArt_art _

/-! ### Special type -/

section
variable [Weighted] [Packets] [GLq.Theory]

lemma special_entry (hρ : ρ.Good) (ne : q ≠ p) (hr : e.Attached ρ r)
    (hi : (Probe.iw (q := q)).Hits p e) {χ} (hs : IsSt (e.loc q) χ) :
    ∃ b, Special (r.loc q) b ∧ oToC p b = χ (πq q) := by
  have h := (hr.cent_close hρ ne (Classify.st_central (e.generic q) hs)).integral (Integral.one p)
  rw [SmChar.pow_apply] at h
  obtain ⟨b, hb⟩ := (Integral.of_pow (by decide) h).exists_oToC
  rw [← Probe.dia_one_one] at hi
  have comp := hr.compat hρ ne
  have hp : HasParam (e.loc q) χ (χ / ν q) := .inr ⟨hs, rfl⟩
  refine ⟨b, ⟨⟨?_, ?_⟩, ?_, ?_⟩, hb⟩
  · intro g hg
    apply oToC_injective p
    rw [(hr.dia hρ ne hi _ (inertia_art hg)).1]
    simp [one_add_one_eq_two, map_ofNat]
  · intro g hg
    apply Units.ext
    apply oToC_injective p
    rw [(hr.dia hρ ne hi _ (inertia_art hg)).2]
    simp
  · apply oToC_injective p
    rw [← GR.tr_map, comp.trace hp (prime_art q)]
    simp [hb]
    ring
  · apply oToC_injective p
    change (Units.map _ _).val = _
    rw [← GR.det_map, comp.det_param hp (prime_art q)]
    simp [hb]
    ring

lemma edge_st [Domains] (hρ : ρ.Good) (ne : q ≠ p) (s : ℤ) :
    Edge ρ (Probe.st (q := q) s) (StType s) := by
  refine ⟨Domains.special ρ ne _, ?_⟩
  intro e r hr he
  obtain ⟨χ, hs, -, hc⟩ := (Probe.st_hits_iff ..).mp he
  obtain ⟨b, hb, eq⟩ := special_entry hρ ne hr he.st_iw hs
  rw [← eq, ← map_intCast (oToC p), close_oToC, map_intCast] at hc
  exact ⟨⟨b, hb, hc⟩, fun _ ↦ hb.det⟩

lemma edge_iw [Domains] (hρ : ρ.Good) (ne : q ≠ p) (hu : ¬(ρ.loc q).Unram)
    {s : kBar p} {y} (h : Point ρ (StType (q := q) s) y) :
    Edge ρ (Probe.iw (q := q)) (StType s) := by
  refine ⟨Domains.special ρ ne _, ?_⟩
  intro e r hr he
  obtain ⟨χ, hs, -⟩ := ((Probe.iw_hits_iff _).mp he).resolve_left
    (fun hg ↦ hu (unram_of_good ne hr hg))
  obtain ⟨b, hb, -⟩ := special_entry hρ ne hr he hs
  obtain ⟨b', hb', rfl⟩ := h.good
  exact ⟨⟨b, hb, Special.residue_eq ne hb hb' (GR.continuous_loc hr.continuous _) h.continuous
    ((reduce_loc hr q).trans h.reduce.symm) (by rw [reduce_loc hr]; exact not_unram_bar hu)⟩,
    fun _ ↦ hb.det⟩

end

lemma Normal.special (hx : Normal x a) (ne : q ≠ p)
    (hl : Light (x.loc q)) (hu : ¬(x.loc q).Unram) :
    ∃ s : ℤ, s ^ 2 = 1 ∧ Point x.reduce (StType s) (up (x.loc q)) ∧
      x.reduce.tr (FrobQ q) = (q.val + 1 : ZMod p) * s := by
  have base := base_of_candidate hx.toCandidate ne
  have h₀ : Uni (x.loc q) := ⟨hx.clear q ne hl, base.det⟩
  have hd : ((x.loc q).det (Frob q)).val = q.val := by
    rw [GR.det_loc, hx.det_cyc]; exact cycQ_FrobQ ne
  have h : Uni (up (x.loc q)) := h₀.map _
  have hc : Continuous (up (x.loc q)) :=
    GR.continuous_map base.continuous (continuous_algebraMap ..)
  have ht := h.tame ne hc
  obtain ⟨s, hs, hb⟩ := h.exists_special ht
    (by rw [up, GR.det_map, Units.coe_map, hd]; exact map_natCast (algebraMap ℤ_[p] (OBar p)) _)
    (ht.N_ne_zero hc (not_unram_up hu))
  refine ⟨s, hs, ⟨hc, up_red _, s, hb, map_intCast _ _⟩, ?_⟩
  apply (algebraMap _ (kBar p)).injective
  change (algebraMap _ (kBar p)) ((red (x.loc q)).tr (Frob q)) = _
  rw [← GR.tr_map, ← up_red, GR.reduceBar, GR.tr_map, hb.trace_phi]
  simp

section
variable [Packets] [GLq.Theory] [Weighted] [Domains]

lemma Normal.ready_sph (hx : Normal x a) (ne : q ≠ p) (hl : Light (x.loc q)) :
    Ready x (Probe.sph (q := q)) := by
  by_cases hu : (x.loc q).Unram
  · exact .inl (based_sph ne hu)
  obtain ⟨s, hs, h, ht⟩ := hx.special ne hl hu
  exact .inr ⟨rfl, s, hs, ht, _, edge_st hx.good ne s, h.good⟩

lemma Normal.launch_iw (hx : Normal x a) (ne : q ≠ p) (hl : Light (x.loc q))
    (h : p.val = 2 → ¬(x.reduce.loc q).Unram) :
    Launch x (Probe.iw (q := q)) := by
  by_cases hu : (x.reduce.loc q).Unram
  · exact .inr ⟨rfl, fun e ↦ h e hu, hu, hx.ready_sph ne hl⟩
  obtain ⟨s, -, hp, -⟩ := hx.special ne hl (fun hm ↦ hu (hm.map _))
  exact .inl (.inl ⟨_, edge_iw hx.good ne hu hp, hp.good⟩)

end

/-! ### Rigidifying inertia -/

lemma trace_iner [Weighted] (hρ : ρ.Good) (ne : q ≠ p) (hr : e.Attached ρ r)
    {ξ η : XI q} (hi : HasIner (e.loc q) ξ η) {g : GQp q} (hg : g ∈ inertia q) :
    oToC p ((r.loc q).tr g) = ξ ((cyc q g)⁻¹) + η ((cyc q g)⁻¹) := by
  obtain ⟨_, _, hp, rfl, rfl⟩ := hi
  rw [← GR.tr_map, (hr.compat hρ ne).trace hp (inertia_art hg)]
  rfl

lemma rigid_probe [Weighted] [Packets] [GLq.Theory]
    (hρ : ρ.Good) (ne : q ≠ p) (hr : e.Attached ρ r) :
    ∃ t : Probe q, t.Basic ∧ t.Good ∧ t.Hits p e ∧
      ∀ ⦃e' : Entry⦄ ⦃r'⦄, e'.Attached ρ r' → t.Hits p e' →
        ∀ g ∈ inertia q, (r'.loc q).tr g = (r.loc q).tr g := by
  rcases Classify.cases (e.generic q) with ⟨α, β, hp⟩|hs
  · have hi : HasIner (e.loc q) (iner q α) (iner q β) := ⟨_, _, hp, rfl, rfl⟩
    obtain ⟨t, ht, -, hm, -⟩ := Types.param_test (iner q α) (iner q β)
    refine ⟨.basic t, Probe.basic_basic _, ht, (hm _ (e.generic q)).mpr hi, ?_⟩
    intro e' r' hr' he' g hg
    apply oToC_injective p
    rw [trace_iner hρ ne hr' ((hm _ (e'.generic q)).mp he') hg,
      trace_iner hρ ne hr hi hg]
  obtain ⟨t, ht, -, he, hm⟩ := Types.super_test (e.generic q) hs
  refine ⟨.basic t, Probe.basic_basic _, ht.le, he, ?_⟩
  intro e' r' hr' he' g hg
  obtain ⟨-, χ, hχ, hi⟩ := hm _ (e'.generic q) he'
  exact (Weighted.super_congr hρ hr hρ hr' ne hs hχ hi g hg).symm

lemma based_regular [Weighted] [Packets] [GLq.Theory] [Domains]
    (hx : Normal x a) (ne : q ≠ p) (hl : ¬Light (x.loc q)) (hr : e.Attached x.reduce r)
    (hi : InType (x.loc q) (r.loc q)) :
    ∃ t : Probe q, t.Basic ∧ t.Good ∧ t.Hits p e ∧ Based x t := by
  obtain ⟨t, ht, ht', he, hm⟩ := rigid_probe hx.good ne hr
  have base := base_of_candidate hx.toCandidate ne
  refine ⟨t, ht, ht', he, InType (x.loc q),
    ⟨Domains.regular _ base hl rfl, ?_⟩, InType.refl⟩
  intro e' r' hr' he'
  have hi' : InType (x.loc q) (r'.loc q) := fun g hg ↦
    (hm hr' he' g hg).trans (hi g hg)
  exact ⟨hi', fun _ ↦ hi'.clean base⟩

/-! ### Comparing the spliced seed -/

lemma traces_eq [FrobeniusDensity] {A : Type*} [CommRing A] [TopologicalSpace A] [T2Space A]
    [IsTopologicalRing A] {u v : GR GQ A} (hu : Continuous u) (hv : Continuous v)
    (he : ∀ᶠ q in cofinite, u.tr (FrobQ q) = v.tr (FrobQ q)) : u.tr = v.tr := by
  refine funext fun g ↦ closure_minimal ?_
    (isClosed_eq (GR.continuous_tr hu) (GR.continuous_tr hv)) (dense_FrobQ _ he g)
  rintro _ ⟨q, h, heq, rfl⟩
  simpa only [Set.mem_ofPred_eq, GR.tr_conj]

variable {s : GR GQ (OBar p)} {f : NF 0}

lemma Splice.tr_attached [FrobeniusDensity] (hs : Splice x s f)
    (hr : Entry.Attached ⟨0,0,f⟩ ρ r) : r.tr = s.tr := by
  apply traces_eq hr.continuous hs.continuous
  filter_upwards [hs.almost, eventually_cofinite_ne p, f.good_cofinite] with q he ne h
  apply oToC_injective p
  rw [he.1, oToC_apply, hr.trace_frob ne h]
  simp [Entry.T]

lemma Splice.absIrr (hs : Splice x s f) (hx : Normal x a) : s.AbsIrr :=
  (s.absIrr_map (residue _)).mp ((hx.good.absIrr.map _).of_tr hs.tr.symm)

lemma Splice.congr_attached₂ [FrobeniusDensity] (hs : Splice x s f) (hx : Normal x a)
    {rho} (hr : Attached₂ p rho) :
    ∃ y, rho f = (s.map (oToC p)).change y := by
  let i := algebraMap (OBar p) (Qpbar p)
  let j := (ιp p).symm.toRingHom
  have inj : Function.LeftInverse j (ιp p) := (ιp p).symm_apply_apply
  have eq : (s.map i).tr = ((rho f).map j).tr := by
    apply traces_eq (GR.continuous_map hs.continuous (continuous_algebraMap ..)) (hr.continuous f)
    filter_upwards [hs.almost, eventually_cofinite_ne p, f.good_cofinite] with q he ne h
    rw [GR.tr_map, GR.tr_map, hr.trace_frob f ne h, ← he.1]
    exact (inj _).symm
  have eq' : (s.map (oToC p)).tr = (rho f).tr := by
    ext g
    rw [GR.tr_map, oToC_apply]
    have e := congrFun eq g
    rw [GR.tr_map, GR.tr_map] at e
    change (ιp p) (i (s.tr g)) = _
    rw [e]
    exact (ιp p).apply_symm_apply _
  exact (((hs.absIrr hx).map _).exists_change eq').imp (fun _ h ↦ h.symm)

/-! ### Mild inertia and degeneration to Iwahori -/

lemma mild_pair {π : Rep.{0} ℂ (GLq q)} {u : GR (GQp q) ℂ}
    (hc : Compat π u) (hm : Mild u) {α β} (hp : HasParam π α β)
    {g : GQp q} (hg : g ∈ inertia q) {x} (ha : IsArt q x g) :
    α x = 1 ∧ β x = (u.det g).val ∨
    α x = (u.det g).val ∧ β x = 1 := by
  have h := hc.trace hp ha
  rw [hm g hg, hc.det_param hp ha] at h
  rw [hc.det_param hp ha]
  have z : (α x - 1)*(β x - 1) = 0 := by linear_combination h
  rcases mul_eq_zero.mp z with e|e <;> simp [sub_eq_zero.mp e]

lemma mild_unram {u : GR (GQp q) ℂ} (hu : u.Unram) : Mild u := fun g hg ↦ by
  rw [GR.det_apply, GR.tr, hu g hg]
  simp [one_add_one_eq_two]

lemma pair_unram {π : Rep.{0} ℂ (GLq q)} {u : GR (GQp q) ℂ}
    (hc : Compat π u) (hu : u.Unram) {α β} (hp : HasParam π α β)
    {g : GQp q} (hg : g ∈ inertia q) {x} (ha : IsArt q x g) :
    α x = 1 ∧ β x = 1 := by
  simpa [GR.det_apply, hu g hg] using mild_pair hc (mild_unram hu) hp hg ha

lemma mild_hasParam [GLq.Theory] [Packets] {rho} (hr : Attached₂ p rho)
    (ne : q ≠ p) (hm : Mild ((rho f).loc q)) :
    ∃ α β, HasParam (f.loc q) α β :=
  (Classify.cases (f.generic q)).resolve_right fun hs ↦ hm.not_absIrr (hr.super f ne hs)

lemma good_of_unram₂ [GLq.Theory] [Packets] {rho} (hr : Attached₂ p rho)
    (ne : q ≠ p) (hu : ((rho f).loc q).Unram) : f.Good q := by
  obtain ⟨α, β, hp⟩ := mild_hasParam hr ne (mild_unram hu)
  rw [f.good_iff, Spherical.k_iff (f.generic q)]
  have hc := hr.compat f ne
  refine ⟨_, _, hp.resolve_right ?_, ?_, ?_⟩
  · rintro ⟨hs, -⟩
    obtain ⟨g, hg, x, ha, hn⟩ := hr.st_ram f ne hs
    exact hn (by rw [hu _ hg, (pair_unram hc hu hp hg ha).1, one_smul, Units.val_one])
  · ext u
    exact (pair_unram hc hu hp (art_uq_mem u) (isArt_art _)).1
  · ext u
    exact (pair_unram hc hu hp (art_uq_mem u) (isArt_art _)).2

open Polynomial in
lemma rf_one_root (ne : q ≠ p) {x : ℤ_[q]ˣ} (hx : rf q x = 1) :
    ∃ y : ℤ_[q]ˣ, y ^ p.val = x := by
  let f := Polynomial.X ^ p.val - C x.val
  have d : ‖(p.val : ℤ_[q])‖ = 1 := by
    change ‖((p.val : ℤ_[q]) : ℚ_[q])‖ = 1
    rw [PadicInt.coe_natCast, Padic.norm_natCast_eq_one_iff]
    exact (Nat.coprime_primes q.2 p.2).mpr fun e ↦ ne (Subtype.ext e)
  have h : ‖aeval (1 : ℤ_[q]) f‖ < ‖aeval (1 : ℤ_[q]) (derivative f)‖ ^ 2 := by
    have h := ((rf_eq q 1 x).mp (by simp [hx])).trans_lt (r_lt q)
    simpa [val_uq, f, derivative_X_pow, d] using! h
  obtain ⟨z, hz, -⟩ := hensels_lemma h
  have e : z ^ p.val = x.val := by simpa [f, sub_eq_zero] using hz
  have hu : IsUnit z := (isUnit_pow_iff p.2.ne_zero).mp (e.symm ▸ x.isUnit)
  exact ⟨hu.unit, Units.ext (by rw [Units.val_pow_eq_pow_val]; exact e)⟩

lemma as_tame (ne : q ≠ p) {ξ : XI q} (hξ : ∀ x, ξ x ^ p.val = 1) :
    ∃ χ, ξ = tame q χ ∧ χ ^ p.val = 1 := by
  let g := ξ.toMonoidHom.toHomUnits
  have hk : (rf q).ker ≤ g.ker := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := rf_one_root ne hx
    exact Units.ext (show ξ (y ^ p.val) = 1 by rw [map_pow, hξ])
  obtain ⟨φ, hφ⟩ := ((rf q).liftOfSurjective (surjective_rf q)).symm.surjective ⟨g, hk⟩
  let χ := (Units.coeHom _).comp φ
  have e : ξ = tame q χ := by
    ext x
    exact (congrArg (fun v ↦ (v.1 x).val) hφ).symm
  refine ⟨χ, e, ?_⟩
  apply tame_injective q
  rw [map_pow, map_one, ← e]
  ext x
  rw [SmChar.pow_apply, hξ, SmChar.one_apply]

lemma dia_agree {χ ψ χ' ψ' : XT q}
    (hχ : χ ^ p.val = 1) (hψ : ψ ^ p.val = 1)
    (hχ' : χ' ^ p.val = 1) (hψ' : ψ' ^ p.val = 1) :
    Probe.Agree p (.dia χ ψ) (.dia χ' ψ') := by
  apply Probe.Agree.char
  intro g
  have red (α β : XT q) (ha : α ^ p.val = 1) (hb : β ^ p.val = 1) :
      Red p (dia q α β g) 1 := by
    apply Red.of_prime
    rw [dia_apply, mul_pow, ← MonoidHom.pow_apply, ← MonoidHom.pow_apply, ha, hb]
    simp
  exact (red _ _ hχ hψ).close (red _ _ hχ' hψ')

lemma mild_dia [Packets] [GLq.Theory] {rho} (hr : Attached₂ p rho)
    (ne : q ≠ p) (hm : Mild ((rho f).loc q))
    (hd : ∀ g ∈ inertia q, (((rho f).loc q).det g).val ^ p.val = 1) :
    ∃ t : Probe q, t.Good ∧ t.Hits p ⟨0,0,f⟩ ∧ Probe.Agree p t .iw := by
  obtain ⟨α, β, hp⟩ := mild_hasParam hr ne hm
  have h (u) : iner q α u ^ p.val = 1 ∧ iner q β u ^ p.val = 1 := by
    have h := mild_pair (hr.compat f ne) hm hp (art_uq_mem u) (isArt_art _)
    rw [iner_apply, iner_apply]
    rcases h with ⟨ha, hb⟩|⟨ha, hb⟩ <;>
      simp [-GR.det_loc, ha, hb, hd _ (art_uq_mem u)]
  obtain ⟨χ, eα, hχ⟩ := as_tame ne fun u ↦ (h u).1
  obtain ⟨ψ, eβ, hψ⟩ := as_tame ne fun u ↦ (h u).2
  refine ⟨.dia χ ψ, Probe.dia_good _ _, ?_, ?_⟩
  · rw [Probe.dia_hits, Entry.mk_zero_loc]
    exact ⟨α, β, hp, eα, eβ⟩
  · rw [← Probe.dia_one_one]
    exact dia_agree hχ hψ (one_pow _) (one_pow _)

lemma Splice.launch
    [Weighted] [Packets] [GLq.Theory] [Domains] [FrobeniusDensity] [DelTwo]
    (hs : Splice x s f) (hx : Normal x a) (ne : q ≠ p) :
    ∃ u t : Probe q, u.Good ∧ u.Hits p ⟨0,0,f⟩ ∧ Probe.Agree p u t ∧ t.Basic ∧ Launch x t := by
  by_cases hl : Light (x.loc q)
  · by_cases hg : f.Good q
    · exact ⟨.sph, .sph, Probe.sph_good, (Probe.sph_hits _).mpr hg, .refl _, Probe.sph_basic,
        .inl (hx.ready_sph ne hl)⟩
    obtain ⟨rho, hr⟩ := DelTwo.exists_rho p
    obtain ⟨y, e⟩ := hs.congr_attached₂ hx hr
    have h2 (hp : p.val = 2) : ¬(x.reduce.loc q).Unram := fun hu ↦
      hg (good_of_unram₂ hr ne (by
        rw [e, GR.loc_change, GR.loc_map]
        exact (((hs.at_place q ne).unram hp hu).map _).change y))
    have facts (g) (hg : g ∈ inertia q) :
        ((rho f).loc q).tr g = 1 + (((rho f).loc q).det g).val ∧
        (((rho f).loc q).det g).val ^ p.val = 1 := by
      rw [e, GR.loc_change, GR.loc_map, GR.tr_change, GR.det_change, GR.tr_map, GR.det_map]
      obtain ⟨ht, hd⟩ := (hs.at_place q ne).light hl g hg
      constructor
      · rw [ht, map_add, map_one]; rfl
      · change (oToC p _) ^ _ = _
        rw [← map_pow]
        rcases hd with hd|⟨hp, hd⟩
        · rw [hd, Units.val_one, one_pow, map_one]
        · rw [hd, Units.val_neg, Units.val_one, map_pow, map_neg, map_one, hp,
            neg_one_sq]
    obtain ⟨u, hu, hit, agree⟩ := mild_dia (f := f) hr ne (fun g hg ↦ (facts g hg).1)
      (fun g hg ↦ (facts g hg).2)
    exact ⟨u, .iw, hu, hit, agree, Probe.iw_basic, hx.launch_iw ne hl h2⟩
  obtain ⟨r, hr⟩ := (hs.residual hx.good).exists_attached hx.good
  have hi : InType (x.loc q) (r.loc q) := fun g hg ↦ by
    rw [GR.tr_loc, hs.tr_attached hr]
    exact (hs.at_place q ne).regular hl g hg
  obtain ⟨t, ht, good, hit, based⟩ := based_regular hx ne hl hr hi
  exact ⟨t, t, good, hit, .refl _, ht, .inl (.inl based)⟩

/-! ### Diamond change -/

lemma clean_of_tau {s : RepO p q} (hc : Continuous s)
    (ht : Tame s) (h : s.det (tau q) = 1) : Clean s := fun g hg ↦ by
  obtain ⟨y, hy, hw⟩ := tau_wild hg
  have hyd : s.det y = 1 := by
    refine closure_minimal ?_ (isClosed_eq (GR.continuous_det hc) continuous_const) hy
    rintro _ ⟨n, rfl⟩
    simp [h]
  have hgid : s.det (g / y) = 1 := Units.ext (by
    rw [GR.det_apply, ht.wild _ hw, Units.val_one, Matrix.det_one, Units.val_one])
  rwa [map_div, hyd, div_one] at hgid

section
variable [Weighted] [Packets] [GLq.Theory] {χ : XT q}

lemma mild_dia_entry (hρ : ρ.Good) (ne : q ≠ p)
    (hr : e.Attached ρ r) (he : (Probe.dia χ 1).Hits p e) :
    Mild (r.loc q) := fun g hg ↦ by
  apply oToC_injective p
  obtain ⟨ht, hd⟩ := hr.dia hρ ne he _ (inertia_art hg)
  rw [map_add, map_one, ht, hd]
  simp [add_comm]

lemma edge_dia [Domains] (hρ : ρ.Good) (h : ScalarSpot ρ q) (odd : p.val ≠ 2) (hχ : χ ≠ 1)
    (hr : e.Attached ρ r) (he : (Probe.dia χ 1).Hits p e) :
    ∃ B, Edge ρ (.dia χ 1) B ∧ HasGap ρ B := by
  let d := (r.loc q).det (tau q)
  have hp : Point ρ (MixType d) (r.loc q) :=
    ⟨GR.continuous_loc hr.continuous _, reduce_loc hr q, mild_dia_entry hρ h.ne hr he, rfl⟩
  have hne : d ≠ 1 := fun eq ↦ hχ (by
    have hu := clean_of_tau hp.continuous (hp.mix_tame h) eq
    ext v
    obtain ⟨x, rfl⟩ := surjective_rf q v
    have hd := (hr.dia hρ h.ne he x (isArt_art _)).2
    rw [hu _ (art_uq_mem x)] at hd
    simpa using hd.symm)
  refine ⟨MixType d, ⟨Domains.mix h hne, ?_⟩, mix_gap h hp⟩
  intro e' r' hr' he'
  refine ⟨⟨mild_dia_entry hρ h.ne hr' he', Units.ext ?_⟩, fun h2 ↦ (odd h2).elim⟩
  apply oToC_injective p
  have hg := inertia_art (tau_mem q)
  exact (hr'.dia hρ h.ne he' _ hg).2.trans (hr.dia hρ h.ne he _ hg).2.symm

end

lemma ScalarSpot.dvd (h : ScalarSpot ρ q) : p.val ∣ q.val - 1 :=
  (ZMod.natCast_eq_zero_iff ..).mp (by rw [Nat.cast_sub q.2.one_lt.le, h.cast]; simp)

lemma ScalarSpot.two_lt (h : ScalarSpot ρ q) : 2 < q.val := by
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt q.2.one_lt) h.dvd
  have := p.2.one_lt
  omega

lemma ScalarSpot.character (h : ScalarSpot ρ q) :
    ∃ χ : XT q, χ ≠ 1 ∧ χ ^ p.val = 1 := by
  have hd : p.val ∣ Nat.card (ZMod q)ˣ := by
    rw [Nat.card_units, Nat.card_eq_fintype_card, ZMod.card]
    exact h.dvd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p.val hd
  obtain ⟨e⟩ := IsCyclic.monoidHom_equiv_self (ZMod q)ˣ ℂ
  obtain ⟨φ, rfl⟩ := e.surjective x
  rw [MulEquiv.orderOf_eq] at hx
  refine ⟨(Units.coeHom _).comp φ, fun he ↦ p.2.ne_one ?_, ?_⟩
  · have : φ = 1 := MonoidHom.ext fun g ↦ Units.ext (DFunLike.congr_fun he g)
    rw [← hx, this, orderOf_one]
  · have hp : φ ^ p.val = 1 := hx ▸ pow_orderOf_eq_one _
    ext g
    have := DFunLike.congr_fun hp g
    rw [MonoidHom.pow_apply] at this ⊢
    exact (Units.val_pow_eq_pow_val ..).symm.trans (congrArg Units.val this)

lemma spot_of_iw [Weighted] [Packets] [GLq.Theory]
    (hρ : ρ.Good) (ne : q ≠ p) (hu : (ρ.loc q).Unram)
    (hc : ∃ c : ZMod p, (ρ (FrobQ q)).val = c • (1 : M₂ (ZMod p)))
    (he : e.Residual ρ) (hi : (Probe.iw (q := q)).Hits p e) (hb : ¬e.Good q) :
    ScalarSpot ρ q := by
  obtain ⟨r, hr⟩ := he.exists_attached hρ
  have hg : ρ.gap q = 0 := by
    apply (algebraMap _ (kBar p)).injective
    rw [map_zero, ← GR.gap_map]
    change ρ.toBar.gap q = _
    rw [← hr.reduce, GR.reduceBar, GR.gap_map, hr.gap_zero hρ ne hi hb, map_zero]
  refine ⟨ne, ?_, hu, hc⟩
  obtain ⟨c, hc⟩ := hc
  rw [GR.gap_eq_zero_iff] at hg
  have ht : (ρ.tr (FrobQ q)) ^ 2 = 4 * (ρ.det (FrobQ q)).val := by
    simp [GR.tr, GR.det_apply, hc]
    ring
  rw [ht, ← mul_assoc] at hg
  have eq := mul_right_cancel₀ (ρ.det (FrobQ q)).ne_zero hg
  rw [← sub_eq_zero, ← sq_eq_zero_iff]
  linear_combination -eq

end OAI.NumberTheory.Transcendence.Modularity.Seed
