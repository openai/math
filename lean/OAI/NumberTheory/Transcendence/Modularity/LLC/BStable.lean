module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BMarker

/-!
# Supersingular partition and local stabilizers

The first lemma here reduces stabilizers at interior points to an
elementary column condition. The rest proves stability and the
supersingular stabilizer claim.
-/

noncomputable section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open scoped Matrix

variable {q : Nat.Primes} {m n : Lvl}

public lemma Mark.killed_single {R : Type} [CommRing R]
    (α : Mark m R) (hm : Safe q m) (v) :
    (q.val ^ m.depth q) • α.col (Col.single q v) = 0 := by
  have hu : IsUnit (hm.away.val : ℤ_[q]) := by
    exact Lvl.Safe.away_unit hm (fun h => by
      have := h.map PadicInt.toZMod
      simp at this)
  obtain ⟨w,rfl⟩ : ∃ w : Fin 2 → ℤ_[q], hm.away.val • w = v :=
    ⟨hu.unit⁻¹.val • v, by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[q], smul_smul,hu.mul_val_inv,one_smul]⟩
  rw [map_nsmul,map_nsmul, ← mul_smul,mul_comm,hm.away_mul, α.killed_col]

open GLAd in
private lemma moveModel [Moves] {x : (X m).pt (kBar q)} {α} (hx : Models x α)
    (k : GLq.K q) :
    ∃ p : Vec m →+ α.E.Pt,
      Models ((move (Dom.single_K m k.property)).pt x) ⟨α.E,p⟩ ∧
      ∀ v, p (Col.mod m v) - α.col v =
        α.col (Col.single q ((GLq.integral q k).val *ᵥ Col.proj q v - Col.proj q v)) := by
  let u : GLAd.K := ⟨_,(GLAd.single_mem_K _ _).mpr k.property⟩
  rw [move_K (le_refl m) u]
  refine ⟨(α.change (GLAd.red m u)).mark, hx.change _, fun v => ?_⟩
  rw [← Mark.col_apply, Mark.change_col_K, ← map_sub]
  apply congrArg α.col
  refine Col.proj_ext fun r => ?_
  rw [map_sub, Col.proj_mulVec,
    show (integral u).val.map (ZHat.proj r) = (GLq.integral r (comp r u)).val from
      Matrix.ext fun _ _ => integral_apply ..]
  obtain rfl|hne := eq_or_ne r q
  · rw [Col.proj_single, show comp r u = k from Subtype.ext (by simp [u,single])]
  · rw [Col.proj_single_ne hne, show comp r u = 1 from Subtype.ext (by simp [u,single,hne])]
    simp

public lemma Models.local_stabilizes_iff [Moves] {x : (X m).pt (kBar q)} {α} (hx : Models x α)
    (k : GLq.K q) :
    (move (Dom.single_K m k.property)).pt x = x ↔
      ∀ v, α.col (Col.single q ((GLq.integral q k).val *ᵥ v)) = α.col (Col.single q v) := by
  obtain ⟨p,hp,he⟩ := moveModel hx k
  have hm := hx.safe
  constructor
  · intro eq
    rw [eq] at hp
    let e := hx.toIso hp
    have h (v : Vec m) :
        (q.val ^ m.depth q) • (e.iso.pt (α.mark v) - α.mark v) = 0 := by
      obtain ⟨w,rfl⟩ := Col.mod_surjective m v
      rw [e.pt_mark]
      change _ • (p _ - α.col w) = _
      rw [he, α.killed_single hm]
    let β := α.restrict hm.away_le
    have hi (v) : e.iso.pt (β.mark v) = β.mark v := by
      obtain ⟨w,rfl⟩ := Vec.reduce_surjective hm.away_le v
      rw [Mark.restrict_mark_reduce,map_nsmul,
        show m.val / hm.away.val = q.val ^ m.depth q from
          Nat.div_eq_of_eq_mul_right hm.away.pos hm.away_mul.symm,
        ← sub_eq_zero, ← smul_sub]
      exact h w
    have hr : e.iso = EC.Iso.refl α.E :=
      congrArg Mark.Iso.iso (((hx.restrict hm.away_le
        hm.away_safe.good_kBar).subsingleton_iso β).allEq ⟨_,hi⟩ (.refl β))
    intro v
    specialize he (Col.single q v)
    rw [Col.proj_single] at he
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← he]
    rw [sub_eq_zero]
    exact (e.pt_mark _).symm.trans (by rw [hr, EC.Iso.refl_pt]; rfl)
  · intro h
    have hpa : p = α.mark := by
      apply AddMonoidHom.ext
      intro v
      obtain ⟨w,rfl⟩ := Col.mod_surjective m v
      rw [← sub_eq_zero, ← Mark.col_apply, he, map_sub,map_sub,h,sub_self]
    rw [hpa] at hp
    exact hp.unique hx

namespace StrataSpec

variable [EC.KernelTheory] {x : (X m).pt (kBar q)} {α : Mark m (kBar q)}

omit [EC.KernelTheory] in
private lemma test (hx : Models x α) :
    AtSS x ↔ α.E.Supersingular q := by
  constructor
  · rintro ⟨E,hj,h⟩
    rw [hx.jm_pt, POne.fin_inj] at hj
    obtain ⟨e⟩ := (EC.j_iff ..).mp hj
    intro P hP
    have : e.pt P = 0 := h _ (by rw [← map_nsmul,hP,map_zero])
    exact (map_eq_zero_iff _ e.pt.injective).mp this
  · exact fun h => ⟨_,hx.jm_pt,h⟩

open Polynomial in
private lemma fin (q : Nat.Primes) (m : Lvl) :
    Set.Finite {x : (X m).pt (kBar q) | AtSS x} := by
  classical
  let d := q.val ^ 2
  let p : Polynomial (kBar q) := .X ^ d - .X
  have hd : 1 < d := one_lt_pow₀ q.property.one_lt (by decide)
  have hp : p ≠ 0 := sub_ne_zero.mpr (fun h => by
    have := congrArg natDegree h
    rw [natDegree_X_pow,natDegree_X] at this
    exact hd.ne' this)
  refine (((Fiber.xmap (kBar q) (jm m)).finite_preimage
    (p.roots.toFinset.finite_toSet.image (fun j => Fiber.ofPt (POne.fin j)))).preimage
      (Fiber.ofPt_injective.injOn)).subset ?_
  rintro x ⟨E,hj,h⟩
  rw [Set.mem_preimage,Set.mem_preimage,Fiber.xmap_ofPt,hj]
  apply Set.mem_image_of_mem
  apply Multiset.mem_toFinset.mpr
  exact (mem_roots hp).mpr (by
    simpa [p,d,IsRoot,sub_eq_zero] using (EC.KernelTheory.charLaw (kBar q) q).ss_j E h)

omit [EC.KernelTheory] in
private lemma forget (e : m ≤ n) (x : (X n).pt (kBar q)) :
    AtSS ((move (Dom.one e)).pt x) ↔ AtSS x := by
  rw [move_one e, AtSS,fallback, ← Scheme.pt.pt_comp, deck_jm, AtSS]

section
omit [EC.KernelTheory]

private lemma interior (hx : AtSS x) : x.support ∈ Y m :=
  let ⟨_,e,_⟩ := hx
  (POne.support_mem ((jm m).pt x)).mpr ⟨_,e⟩

private lemma map (x : (X m).pt (kBar q)) (σ : kBar q →+* kBar q) :
    AtSS (x.map σ) ↔ AtSS x := by
  obtain ⟨n,e,hn⟩ := Lvl.exists_ge_safe q m
  obtain ⟨x,rfl⟩ := (move (Dom.one e)).ac_surjective x
  rw [← Scheme.pt.pt_map, forget e, forget e]
  by_cases hx : x.support ∈ Y n
  · obtain ⟨α,ha⟩ := Models.exists_of_interior hn.good_kBar hx
    rw [test ha, test (ha.map σ), Mark.map_E]
    constructor
    · intro h P hP
      exact EC.Pt.map_injective σ.injective
        ((h _ (by rw [← EC.Pt.map_nsmul, hP, EC.Pt.map_zero])).trans (EC.Pt.map_zero _).symm)
    · intro h P hP
      obtain ⟨Z,rfl⟩ := EC.of_nsmul_eq_zero _ σ q.property.ne_zero hP
      have hZ := h Z (EC.Pt.map_injective σ.injective (by simp only [EC.Pt.map_nsmul, hP, EC.Pt.map_zero]))
      rw [hZ, EC.Pt.map_zero]
  · exact iff_of_false (fun h => hx (by simpa only [Scheme.pt.support_map] using interior h)) (fun h => hx (interior h))

end

variable [MarkerLaw]

private lemma safe_move (hm : Safe q m) {g} (hg : Dom m n g)
    (x : (X n).pt (kBar q)) :
    AtSS ((move hg).pt x) ↔ AtSS x := by
  obtain ⟨c,_,hs,_⟩ := hg.exists_scaled
  by_cases hx : x.support ∈ Y n
  · rw [← move_central_mul hg c]
    obtain ⟨α,ha⟩ := Models.exists_of_interior (hm.mono hg.le).good_kBar hx
    obtain ⟨β,hb⟩ := ha.exists_move hs.dom hm.good_kBar
    obtain ⟨φ,hφ⟩ := links_special hs ha hb
    rw [test hb,test ha]
    exact ((EC.KernelTheory.law _).ss_iff φ hφ.ne_zero _).symm
  · exact iff_of_false (fun h => hx ((move_interior ..).mp (interior h))) (fun h => hx (interior h))

private lemma stableAux (q : Nat.Primes) : Stable q where
  finite := fin q
  map := map
  moves {m n g} hg x := by
    obtain ⟨a,e,ha⟩ := Lvl.exists_ge_safe q m
    obtain ⟨b,d,h⟩ := ((Filter.eventually_ge_atTop n).and (eventually_dom a g)).exists
    obtain ⟨x,rfl⟩ := (move (Dom.one d)).ac_surjective x
    rw [forget d, ← Scheme.pt.pt_comp, move_one_comp d hg, ← move_comp_one h e,
      Scheme.pt.pt_comp, forget e, safe_move ha h]

variable [Moves]

omit [Moves] [MarkerLaw] [EC.KernelTheory] in
public lemma _root_.OAI.NumberTheory.Transcendence.Modularity.LLC.Models.col_single_ss
    (hx : Models x α) (h : isSS x) (v) :
    α.col (Col.single q v) = 0 := by
  have ss := (test hx).mp h.2
  have aux (d : ℕ) (P : α.E.Pt) (h : (q.val ^ d) • P = 0) : P = 0 := by
    induction d with
    | zero => simpa using h
    | succ d ih => exact ih (ss _ (by rwa [← mul_smul, ← pow_succ']))
  exact aux _ _ (α.killed_single hx.safe v)

public theorem StableLaw.assemblyStep : StableLaw where
  stable := stableAux
  ss_models hx := (and_iff_right (stableAux _)).trans (test hx)
  ss_K hm _ hk x := by
    obtain ⟨α,hx⟩ := x.models hm
    exact SS.pt_injective ((hx.local_stabilizes_iff ⟨_,hk⟩).mpr fun _ => by
      rw [hx.col_single_ss x.property,hx.col_single_ss x.property])

end StrataSpec

end OAI.NumberTheory.Transcendence.Modularity.LLC
