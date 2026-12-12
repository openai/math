module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.DatumRepolarize
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.LevelDatum
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean

/-!
# Adapter properties and subdomains

Completes the domain theory.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets

open Groups Matrix Exponential.Siegel Set
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}


variable {L : Subgroup (GL n ℂ)}

lemma Grades.subgroup (d : Grades G x) (h : L ≤ G) : Grades L x :=
  fun A hA => d A (lieOf_mono h hA)

lemma Cartan.subgroup (d : Cartan G x) (h : L ≤ G) (d' : QRed L)
    (hm : x deligneI ∈ L) : Cartan L x := by
  refine ⟨mem_subgroupCenter.mpr ⟨L.mul_mem hm hm,
    fun a ha => (mem_subgroupCenter.mp d.1).2 a (h ha)⟩, ?_⟩
  convert d.2.inter_right d'.der.closed.isClosed_euclidean using 1
  ext u
  exact ⟨fun ⟨hu, he⟩ => ⟨⟨Subgroup.commutator_mono h h hu, he⟩, hu⟩,
    fun ⟨⟨_, he⟩, hu⟩ => ⟨hu, he⟩⟩

lemma noTrivial_mt (x : HMap n) : NoTrivial (mt x) x :=
  fun _ _ hc hr _ hm => (mt x).commutator_le_self.trans (mt_le hc hr hm)

lemma Datum.subdatum_mt (d : Datum G x) (hr : Reductive (mt x)) :
    Subdatum G x (mt x) x := by
  have d' : QRed (mt x) := ⟨closed_mt, rational_mt,
    connected_mt d.hodge.regular d.hodge.map_one, hr⟩
  exact ⟨d.mt_le, ⟨d', d.hodge.restrict (mem_mt x), d.grades.subgroup d.mt_le,
    d.cartan.subgroup d.mt_le d' (mem_mt x _), noTrivial_mt _⟩, mem_realOrbit _ _⟩

lemma Realization.full (R : Realization G x g) :
    ∃! A : Adapter G x g, A.toRealization = R := by
  obtain ⟨e, he⟩ := R.M.exists_ident R.datum.qred R.datum.hodge R.sym R.fits
  refine ⟨⟨R, e, he⟩, rfl, ?_⟩
  rintro ⟨S, f, hf⟩ (h : S = R)
  subst S
  congr 1
  exact Homeomorph.ext fun z => Subtype.ext (R.M.left.push_inj R.datum.qred R.datum.hodge
    (orbit_of_domain (f z).prop) (orbit_of_domain (e z).prop) ((hf z).trans (he z).symm))

namespace Adapter

variable (A : Adapter G x g)

include A in
lemma clopen : IsClopen {y : realOrbit G x | y.val ∈ domain G x} :=
  (A.M.characterizes A.datum.qred A.datum.hodge A.sym A.fits).2

lemma ident_exists (hy : y ∈ domain G x) : ∃ t, (A.ident t).val = y := by
  obtain ⟨t, ht⟩ := A.ident.surjective ⟨y, hy⟩
  exact ⟨t, congrArg Subtype.val ht⟩

lemma ident_eq (hy : y ∈ orbit G x) (t : loc A.D)
    (he : A.M.left.push y = A.M.right.push (symH t.val)) :
    (A.ident t).val = y :=
  A.M.left.push_inj A.datum.qred A.datum.hodge (orbit_of_domain (A.ident t).prop)
    hy ((A.ident_fits t).trans he.symm)

lemma ident_base (t : loc A.D) (ht : t.val = A.base) : (A.ident t).val = x :=
  A.ident_eq (orbit_self _ _) t (ht.symm ▸ A.fits)

include A in
lemma transitive (hy : y ∈ domain G x) :
    ∃ a ∈ ⁅G, G⁆, IsRationalPoint ℝ a ∧ conjH a x = y := by
  obtain ⟨t, rfl⟩ := A.ident_exists hy
  obtain ⟨a, ha, hr, he⟩ :=
    A.M.match_exists A.datum.qred A.datum.hodge A.sym A.fits t.prop
  exact ⟨a, ha, hr, (A.ident_eq ⟨a, G.commutator_le_self ha, rfl⟩ t he).symm⟩

lemma ident_datum (t : loc A.D) : Datum G (A.ident t).val :=
  A.datum.orbit (domain_subset (A.ident t).prop)

lemma ident_conj (t u : loc A.D) {a b} (ha : a ∈ G) (hb : b ∈ A.H)
    (hab : A.M.left.proj a = A.M.right.proj b) :
    conjH a (A.ident t).val = (A.ident u).val ↔ conjH b (symH t.val) = symH u.val := by
  rw [← (A.M.left.push_inj A.datum.qred A.datum.hodge).eq_iff
      (orbit_conj (orbit_of_domain (A.ident t).prop) ha) (orbit_of_domain (A.ident u).prop),
    ← (A.M.right.push_inj A.sym.qred A.sym.hodge).eq_iff
      (orbit_conj (A.sym.orbit_of_loc t.prop) hb) (A.sym.orbit_of_loc u.prop),
    A.M.left.push_conj (A.ident_datum t).hodge.mem ha,
    A.M.right.push_conj (A.sym.of_loc t.prop).mem hb,
    A.ident_fits, A.ident_fits, hab]

lemma ident_mt (t : loc A.D) :
    A.M.left.proj '' (mt (A.ident t).val : Set (GL n ℂ)) =
      A.M.right.proj '' (symMT t.val : Set (GL (Idx g) ℂ)) := by
  unfold symMT
  rw [A.M.left.mt_image A.datum.qred (A.ident_datum t).hodge.mem,
    A.M.right.mt_image A.sym.qred (A.sym.of_loc t.prop).mem, A.ident_fits]

include A in
lemma mt_subdatum (hy : y ∈ domain G x) : Subdatum G x (mt y) y := by
  obtain ⟨t, rfl⟩ := A.ident_exists hy
  have h := A.ident_datum t
  have hr : Reductive (mt (A.ident t).val) := by
    apply A.M.left.red_reflect A.datum.qred h.mt_le closed_mt
    have hs := A.sym.of_loc t.prop
    rw [← A.M.left.mt_push A.datum.qred h.hodge.mem, A.ident_fits, A.M.right.mt_push A.sym.qred hs.mem]
    exact (A.M.right.qred_map hs.mt_le (symMT_sym hs.siegel).qred).reductive
  exact ⟨h.mt_le, (h.subdatum_mt hr).datum, domain_subset hy⟩

lemma ident_cm (t : loc A.D) : IsCMPoint t.val ↔ IsTorus (mt (A.ident t).val) := by
  have h := A.mt_subdatum (A.ident t).prop
  have hs := A.sym.of_loc t.prop
  rw [cm_iff_torus hs.siegel,
    (A.M.right.sub hs.mt_le (A.M.right.mt_image A.sym.qred hs.mem)).torus_iff
      (symMT_sym hs.siegel).qred,
    (A.M.left.sub h.le (A.M.left.mt_image A.datum.qred (A.ident_datum t).hodge.mem)).torus_iff
      h.datum.qred,
    A.ident_fits]

lemma ident_sub {L : Subgroup (GL n ℂ)} (t : loc A.D)
    (d : Subdatum G x L (A.ident t).val)
    {K : Subgroup (GL (Idx g) ℂ)} (h : K ≤ A.H)
    (hs : SymGroup K t.val)
    (he : A.M.left.proj '' (L : Set (GL n ℂ)) =
      A.M.right.proj '' (K : Set (GL (Idx g) ℂ))) :
    A.pullback (domain L (A.ident t).val) = loc (lieLoc K) ∧
    ∃ B : Adapter L (A.ident t).val g, loc B.D = loc (lieLoc K) ∧
      ∀ u : loc B.D, ∃ v : loc A.D, v.val = u.val ∧ (A.ident v).val = (B.ident u).val := by
  let M : Match L K :=
    { index := A.M.index
      adj := _
      qadj := A.M.left.qred_map d.le d.datum.qred
      left := A.M.left.sub d.le (A.M.left.image_rel d.le)
      right := A.M.right.sub h (he.symm.trans (A.M.left.image_rel d.le)) }
  have iff' (y : HMap n) (hy : HodgeMap L y) (z : Mat g) (hz : SymGroup K z) :
      M.left.push y = M.right.push (symH z) ↔
        A.M.left.push y = A.M.right.push (symH z) := by
    rw [funext_iff, funext_iff]
    refine forall_congr' fun s => ?_
    dsimp only [M, CentralProj.push, Function.comp_apply]
    rw [CentralProj.sub_proj _ _ _ (hy.mem s),
      CentralProj.sub_proj _ _ _ (hz.mem s)]
  have fit := (iff' _ d.datum.hodge _ hs).mpr (A.ident_fits t)
  obtain ⟨e, he⟩ := M.exists_ident d.datum.qred d.datum.hodge hs fit
  let B : Adapter L (A.ident t).val g :=
    ⟨⟨d.datum, K, t.val, hs, M, fit⟩, e, he⟩
  have hv (u : loc B.D) : ∃ v : loc A.D, v.val = u.val ∧ (A.ident v).val = (B.ident u).val := by
    have hu := hs.of_loc u.prop
    have hu' : SymGroup A.H u.val := { A.sym with siegel := hu.siegel, mem := fun s => h (hu.mem s) }
    exact ⟨⟨u.val, hu'.loc_mem⟩, rfl,
      A.ident_eq (realOrbit_subset (d.of_point (B.ident u).prop)) _
        ((iff' _ (B.ident_datum u).hodge _ hu).mp (B.ident_fits u))⟩
  refine ⟨subset_antisymm ?_ ?_, B, rfl, hv⟩
  · rintro _ ⟨v, hv', rfl⟩
    obtain ⟨u, hu⟩ := B.ident_exists hv'
    obtain ⟨w, hw, hw'⟩ := hv u
    rw [← A.ident.injective (Subtype.ext (hw'.trans hu)), hw]
    exact u.prop
  · intro z hz
    obtain ⟨v, he, he'⟩ := hv ⟨z, hz⟩
    exact ⟨v, show (A.ident v).val ∈ _ from he'.symm ▸ (B.ident _).prop, he⟩

lemma ident_mt_domain (t : loc A.D) :
    A.pullback (domain (mt (A.ident t).val) (A.ident t).val) =
      loc (lieLoc (symMT t.val)) :=
  (A.ident_sub t (A.mt_subdatum (A.ident t).prop) (A.sym.of_loc t.prop).mt_le
    (symMT_sym t.prop.1) (A.ident_mt t)).1

lemma sub_adapter (d : Subdatum G x L y) (hy : y ∈ domain G x) :
    ∃ B : Adapter L y g, A.pullback (domain L y) = loc B.D ∧
      ∀ u : loc B.D, ∃ v : loc A.D, v.val = u.val ∧ (A.ident v).val = (B.ident u).val := by
  obtain ⟨t, rfl⟩ := A.ident_exists hy
  have he := A.M.left.image_rel d.le
  have d' := A.M.left.qred_map d.le d.datum.qred
  have h : relMap A.M.left.hom L ≤ A.M.adj := by
    intro _ hu
    obtain ⟨a, ha, rfl⟩ := he.symm.subset hu
    exact A.M.left.mem (d.le ha)
  have hs := A.sym.of_loc t.prop
  have hs' : SymGroup (A.M.right.pre (relMap A.M.left.hom L)) t.val := by
    refine ⟨A.M.right.qred_pre A.sym.qred h d', fun a ha => hs.sim a (A.M.right.pre_le ha),
      hs.siegel, ?_⟩
    have hc := connected_deligne.image hs.hodge.regular
    rw [image_univ] at hc
    intro s
    refine hc.subset_zIdentityComponent (range_subset_iff.mpr ?_) ⟨1, hs.hodge.map_one⟩ (mem_range_self s)
    exact fun u => (A.M.right.comap_mem (hs.mem u)).mpr
      (he.subset ⟨_, d.datum.hodge.mem u, congrFun (A.ident_fits t) u⟩)
  obtain ⟨he, B, hB, hB'⟩ := A.ident_sub t d A.M.right.pre_le hs'
    (he.trans (A.M.right.image_pre A.sym.qred h d').symm)
  exact ⟨B, he.trans hB.symm, hB'⟩

end Adapter

theorem Domains.assemblyStep : Domains where
  datum_of := Datum.orbit
  datum_conj d _ hr := d.conj hr
  abelianLike_of d s := s.orbit d
  torus_conj := mt_conj_torus
  symH_val := Jets.symH_val
  symH_I := Jets.symH_I
  lieLoc_spec := Jets.lieLoc_spec
  sym_loc := SymGroup.loc_mem
  sym_of_loc h hz := h.of_loc hz
  sym_hodge := SymGroup.hodge
  sym_transitive := SymGroup.transitive
  sym_domain := SymGroup.image_domain
  sym_transport h _ ha hr := by
    obtain ⟨z, hz, he⟩ := h.transport ha hr
    exact ⟨z, hz, he.symm⟩
  sym_der h := gsp_der h.le_gsp
  sym_mt := symMT_sym
  cm := cm_iff_torus
  exists_realization := Datum.exists_realization
  full := Realization.full
  ident_base := Adapter.ident_base
  transitive A _ hy := A.transitive hy
  ident_cm := Adapter.ident_cm
  ident_conj := Adapter.ident_conj
  ident_mt := Adapter.ident_mt
  ident_subdomain A _ _ d hy := by
    obtain ⟨B, h, _⟩ := A.sub_adapter d hy
    exact ⟨_, h⟩
  mt_subdatum A _ hy := A.mt_subdatum hy
  ident_mt_domain := Adapter.ident_mt_domain

theorem DomainClopen.assemblyStep : DomainClopen where
  clopen := Adapter.clopen

end OAI.NumberTheory.Transcendence.MixedTate.Jets
