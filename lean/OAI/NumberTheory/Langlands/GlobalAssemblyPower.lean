module

public import OAI.NumberTheory.Langlands.GlobalAssembly.Ledger.Lift

import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Comparing relative classes by powers

Variant of paper 2's final assembly argument. To get an element of
order divisible by a given degree in a high finite Galois quotient,
we use an element in a local Galois group.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Relative

open CFT

variable {G D W C : Type} [Group G] [Finite G] [Group D] [Group W] [CommGroup C]
  {p : D →* G} {q : W →* G} {ρ : Act G C} (R : Relative p ρ) (S : Relative q ρ)

theorem cyc_power (x : D) (y : W) (g : G) (hx : p x = g) (hy : q y = g)
    (gen : Generates g)
    (m : R.ψ (x ^ Nat.card G) = S.ψ (y ^ Nat.card G)) :
    R.cls = S.cls := by
  let := Fintype.ofFinite G
  obtain ⟨z,hz,ez⟩ := R.exists_cycEval_trace x
  obtain ⟨w,hw,ew⟩ := S.exists_cycEval_trace y
  rw [hx] at ez
  rw [hy] at ew
  rw [← hz,← hw,← div_eq_one,← map_div,cyc_mk_eq_one ρ gen,
    map_div,ez,ew,R.trace_generator x (hx.symm ▸ gen),
    S.trace_generator y (hy.symm ▸ gen),m,div_self']
  exact ⟨1,map_one _⟩

theorem pull_power (x : D) (y : W) (g : G) (hx : p x = g) (hy : q y = g)
    (m : R.ψ (x ^ orderOf g) = S.ψ (y ^ orderOf g)) :
    H2.pull _ (Subgroup.zpowers g).subtype R.cls =
    H2.pull _ (Subgroup.zpowers g).subtype S.cls := by
  let H := Subgroup.zpowers g
  suffices (R.res H).cls = (S.res H).cls from
    (R.res_cls H).symm.trans (this.trans (S.res_cls H))
  have h : g ∈ H := Subgroup.mem_zpowers g
  refine (R.res H).cyc_power (S.res H)
    ⟨x,show p x ∈ H by rw [hx]; exact h⟩
    ⟨y,show q y ∈ H by rw [hy]; exact h⟩ ⟨g,h⟩ (Subtype.ext hx) (Subtype.ext hy) ?_ ?_
  · rintro ⟨a,ha⟩
    obtain ⟨n,hn⟩ := mem_powers_iff_mem_zpowers.mpr ha
    exact ⟨n,Subtype.ext hn⟩
  · rw [R.res_psi,S.res_psi,show Nat.card H = _ from Nat.card_zpowers g]
    exact m

end OAI.NumberTheory.Langlands.Relative

open Filter Topology

namespace OAI.NumberTheory.Langlands.GlobalAssembly.Ledger

open Langlands

open Langlands.CFT Langlands.WeilAtlas

variable {F E : GObj} {D W : Type} [Group D] [TopologicalSpace D]
  [Group W] [TopologicalSpace W] {A : Ledger D} {B : Ledger W}

variable [GlobalFormation]

open Langlands.AbsGal in
theorem big_cyclic (i : Posn F) (d : ℕ) [NeZero d] :
    ∃ (E : GObj) (f : High E), f.range ≤ i.range ∧
      ∃ g : f.base.Gal, d ∣ orderOf g := by
  let v := Place.finite (FinPlace.ratEquiv.symm ⟨2,Nat.prime_two⟩)
  let K := v.Comp
  let π := v.loc.galMap
  have e : IsClosedEmbedding π := π.continuous.isClosedEmbedding v.galMap_loc_injective
  let r (x) := ZHat.toZMod d (degree K x).toAdd
  have c : Continuous r := (ZHat.continuous_toZMod d).comp (degree K).continuous
  have h : ∀ᶠ x in 𝓝 1, r x = 0 :=
    (c.tendsto 1).eventually (show ∀ᶠ a in 𝓝 (r 1), a = 0 by simp [r,nhds_discrete])
  rw [e.isEmbedding.isInducing.nhds_eq_comap 1,map_one] at h
  obtain ⟨U,hU,u⟩ := mem_comap.mp h
  obtain ⟨T⟩ := exists_atlas P Q
  obtain ⟨n,hn⟩ := T.basis.mem_iff.mp (inter_mem (i.op.mem_nhds i.range.one_mem) hU)
  let g := (T.f n).q (π (aFrob K))
  refine ⟨_,T.f n,fun _ hx => (hn hx).1,g,?_⟩
  have m : π (aFrob K ^ orderOf g) ∈ (T.f n).range :=
    ((T.f n).one_iff _).mp (by rw [map_pow,map_pow]; exact pow_orderOf_eq_one g)
  have hzero : r (aFrob K ^ orderOf g) = 0 := u (hn m).2
  simpa [r,toAdd_pow,ZMod.natCast_eq_zero_iff] using hzero

variable {f : High F} {h : High E} {b : GArrow F E}

theorem Rich.transition (d : Cut h f.toArrow b) (r : A.Rich) (m : A.Coherent) :
    H2.map _ _ _ _ (P.inflation d).equivariant (r.rel f).cls =
    (r.rel h).cls ^ Nat.card d.down.ker := by
  have := h.fin.gal
  let := Fintype.ofFinite d.down.ker
  have := b.fin.gal
  let := Fintype.ofFinite b.base.Gal
  refine (r.rel h).cls_norm (r.rel f) d.down (.id _) _ _ (fun x => (d.down_q _).symm)
    (fun x hx => ?_)
  change _ = P.map b.base (A.mark f.toArrow x)
  have e := m (A.high f) (A.high h) b.toArrow d.eq x ((A.one_iff ..).mp hx)
  change A.mark _ x = P.norm b.base ((r.rel h).ψ x) at e
  rw [e,← P.coeff_norm]
  exact (Fintype.prod_equiv (.ofBijective _ d.kerMap_bij) _ _
    (fun g => (P.act_sub d g _).symm)).symm

/-- Can match a given finite Galois projection by two lifts agreeing
in the log at the corresponding power. -/
@[expose] def Matches (A : Ledger D) (B : Ledger W) : Prop :=
  ∀ {F : GObj} (f : High F) (g : f.base.Gal),
    ∃ x y, A.proj f x = g ∧ B.proj f y = g ∧
      A.mark f.toArrow (x ^ orderOf g) = B.mark f.toArrow (y ^ orderOf g)

theorem Matches.equal (e : A.Matches B) (r : A.Rich) (s : B.Rich)
    (m : A.Coherent) (n : B.Coherent) (f : High F) :
    (r.rel f).cls = (s.rel f).cls := by
  have : NeZero f.base.degree := ⟨f.pos.ne'⟩
  obtain ⟨E,h,le,g,big⟩ := big_cyclic f.toArrow f.base.degree
  obtain ⟨b,d⟩ := h.exists_cut f.toArrow le
  have := h.fin.gal
  apply (P.inflation d).h2_injective
    (P.fundamental h d.down.ker.subtype Subtype.val_injective).vanH1
  rw [r.transition d m,s.transition d n,← div_eq_one,← div_pow]
  obtain ⟨x,y,hx,hy,xy⟩ := e h g
  let H := Subgroup.zpowers g
  have eq := (r.rel h).pull_power (s.rel h) x y g hx hy xy
  obtain ⟨j,hj⟩ := (P.regular h).generates ((r.rel h).cls / (s.rel h).cls)
  have killed : H2.pull (P.ρ h) H.subtype (P.u h) ^ j = 1 := by
    rw [← map_pow,hj,map_div,div_eq_one]
    exact eq
  have o : orderOf (H2.pull (P.ρ h) H.subtype (P.u h)) = Nat.card H :=
    (P.fundamental h H.subtype Subtype.val_injective).order
  rw [← orderOf_dvd_iff_pow_eq_one,o,show Nat.card H = _ from Nat.card_zpowers g] at killed
  rw [← hj,← pow_mul,← orderOf_dvd_iff_pow_eq_one,(P.regular h).order,
    h.card,d.degree,d.ker_card,mul_comm b.base.degree]
  exact mul_dvd_mul_right (big.trans killed) _

theorem Matches.compare [IsTopologicalGroup D] [IsTopologicalGroup W] [T2Space W]
    (e : A.Matches B) (r : A.Rich) (m : A.Coherent) (d : A.Full ∨ A.Plenty B)
    (t : B.Target) :
    ∃ u : D →ₜ* W, A.Respects B u :=
  lift t m d fun f => exists_approx_same r t (e.equal r t.toRich m t.coherent f)

end OAI.NumberTheory.Langlands.GlobalAssembly.Ledger
