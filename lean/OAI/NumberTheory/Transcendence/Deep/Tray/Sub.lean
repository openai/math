module

public import OAI.NumberTheory.Transcendence.Deep.Tray.Closed
import Mathlib.Algebra.Ring.Shrink
import OAI.NumberTheory.Transcendence.Deep.Tray.Induce

/-!
# Embeddings and sub-trays

* `Tray.Hom.Strong`: embedding, also on residue, inducing filtration
  and degrees.
* `Tray.Closed.subtray`: a closed pair with shadows comes from a strong
  embedding, also in any smaller universe in which both sets fit.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tray

universe u
open Function
variable {B T S : Tray} {φ : T.Hom S}

public section

namespace Hom

/-- Strong embedding. -/
structure Strong (φ : T.Hom S) : Prop extends GA.Hom.Embeds φ.toGA where
  mem_F {n x} : φ.f x ∈ S.F n → x ∈ T.F n
  map_injective : Injective φ.map
  res_map : Injective φ.res.map

lemma IsIso.strong (h : φ.IsIso) : φ.Strong where
  toEmbeds := h.embeds
  mem_F := h.mem_F
  map_injective := h.map_bijective.injective
  res_map := h.res.map_bijective.injective

namespace Strong
variable (h : φ.Strong)
include h

lemma comp {ψ : B.Hom T} (k : ψ.Strong) : (φ.comp ψ).Strong where
  toEmbeds := h.toEmbeds.comp k.toEmbeds
  mem_F hx := k.mem_F (h.mem_F hx)
  map_injective := h.map_injective.comp k.map_injective
  res_map := by rw [comp_res]; exact h.res_map.comp k.res_map

lemma mem_iff {i x} : φ.f x ∈ S.deg i ↔ x ∈ T.deg i :=
  ⟨h.mem, φ.map_mem⟩

lemma mem_F_iff {n x} : φ.f x ∈ S.F n ↔ x ∈ T.F n :=
  ⟨h.mem_F, φ.map_F⟩

lemma mem_J_iff {x} : φ.f0 x ∈ S.J ↔ x ∈ T.J :=
  h.mem_F_iff

lemma f0_injective : Injective φ.f0 :=
  GA.Hom.f0_injective h.injective

lemma src_term : Injective φ.src.term :=
  PLRing.Hom.term_injective.mpr ⟨h.f0_injective, h.map_injective⟩

lemma res_ring : Injective φ.res.ring :=
  res_ring_injective_iff.mpr fun _ => h.mem_J_iff.mp

lemma res_term : Injective φ.res.term :=
  PLRing.Hom.term_injective.mpr ⟨h.res_ring, h.res_map⟩

lemma atLevel {L} (ha : S.At L) : T.At L :=
  ha.of_injective h.injective

lemma image_deg0 {r : Set T} {y : S.deg0} (hy : (y : S) ∈ φ.f '' r) :
    ∃ x : T.deg0, (x : T) ∈ r ∧ φ.f0 x = y := by
  obtain ⟨x, hx, e⟩ := hy
  exact ⟨⟨x, h.mem (e.symm ▸ y.property)⟩, hx, GA.Piece.ext e⟩

lemma range_deg0 {y : S.deg0} (hy : (y : S) ∈ Set.range φ.f) :
    ∃ x, φ.f0 x = y := by
  simpa only [Set.mem_univ, true_and] using h.image_deg0 (r := Set.univ) (y := y)
    (by simpa using hy)

lemma image_J {r : Set T} {ε : S.J} (he : ((ε : S.deg0) : S) ∈ φ.f '' r) :
    ∃ δ : T.J, ((δ : T.deg0) : T) ∈ r ∧ φ.j δ = ε := by
  obtain ⟨x, hx, e⟩ := h.image_deg0 he
  exact ⟨⟨x, h.mem_J_iff.mp (e.symm ▸ ε.property)⟩, hx, Subtype.ext e⟩

lemma image_unit {r : Set T} {v : S.deg0ˣ}
    (hv : (v.val : S) ∈ φ.f '' r) (hi : (v⁻¹.val : S) ∈ φ.f '' r) :
    ∃ u : T.deg0ˣ, (u.val : T) ∈ r ∧ (u⁻¹.val : T) ∈ r ∧ Units.map φ.f0 u = v := by
  obtain ⟨x, hx, ex⟩ := h.image_deg0 hv
  obtain ⟨y, hy, ey⟩ := h.image_deg0 hi
  have e : x * y = 1 := h.f0_injective (by simp [ex, ey])
  exact ⟨⟨x, y, e, by rwa [mul_comm]⟩, hx, hy, Units.ext ex⟩

/-- Factorization through an embedding. -/
lemma exists_lift (g : B.Hom S)
    (hf : ∀ x, g.f x ∈ Set.range φ.f)
    (hm : ∀ m, g.map m ∈ Set.range φ.map) :
    ∃ k, φ.comp k = g := by
  choose u hu using hf
  choose v hv using hm
  let f : B.toCDGA.Hom T.toCDGA := {
    f := {
      toFun := u
      map_zero' := h.injective (by simp [hu])
      map_one' := h.injective (by simp [hu])
      map_add' _ _ := h.injective (by simp [hu])
      map_mul' _ _ := h.injective (by simp [hu])
    }
    map_mem hx := h.mem ((hu _).symm ▸ g.map_mem hx)
    map_sign x := h.injective (by change φ.f (u _) = φ.f (T.sign (u x)); simp [hu])
    map_d x := h.injective (by change _ = φ.f (T.d (u x)); simp [hu])
  }
  have e (x) : φ.f0 (f.f0 x) = g.f0 x := GA.Piece.ext (hu x)
  have mf {i x} (hx : x ∈ B.F i) : f.f x ∈ T.F i :=
    h.mem_F ((hu _).symm ▸ g.map_F hx)
  let k : B.Hom T := {
    toCDGA := f
    map_F := mf
    map_dpow n _ hx := h.f0_injective (by
      rw [e, φ.map_dpow n (mf hx), e]
      exact g.map_dpow n hx)
    log := {
      map := {
        toFun := v
        map_one' := h.map_injective (by simp [hv])
        map_mul' _ _ := h.map_injective (by simp [hv])
      }
      comm m := h.f0_injective (by
        change φ.f0 (T.log.α (v m)) = φ.f0 (f.f0 _)
        rw [← φ.comm, e, hv, g.comm])
    }
    map_dlog m := h.injective (by
      change φ.f (u _) = φ.f (T.dlog (v m))
      rw [hu, φ.map_dlog, hv, g.map_dlog])
  }
  exact ⟨k, ext hu hv⟩

end Strong
end Hom

lemma Closed.image (h : φ.Strong) {r s} (k : T.Closed r s) :
    S.Closed (φ.f '' r) (φ.map '' s) where
  zero := ⟨_, k.zero, map_zero _⟩
  one := ⟨_, k.one, map_one _⟩
  add := by rintro _ _ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩; exact ⟨_, k.add h₁ h₂, map_add _ _ _⟩
  neg := by rintro _ ⟨_, hx, rfl⟩; exact ⟨_, k.neg hx, map_neg _ _⟩
  mul := by rintro _ _ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩; exact ⟨_, k.mul h₁ h₂, map_mul _ _ _⟩
  sign := by rintro _ ⟨_, hx, rfl⟩; exact ⟨_, k.sign hx, φ.map_sign _⟩
  d := by rintro _ ⟨_, hx, rfl⟩; exact ⟨_, k.d hx, φ.map_d _⟩
  dpow n _ hy he := by
    obtain ⟨x, hx, rfl⟩ := h.image_deg0 he
    have t := h.mem_J_iff.mp hy
    exact ⟨_, k.dpow n t hx, congrArg GA.Piece.val (φ.map_dpow n t)⟩
  inv he := by
    obtain ⟨δ, hx, rfl⟩ := h.image_J he
    exact ⟨_, k.inv hx, congrArg GA.Piece.val (φ.map_invOneAdd δ)⟩
  oneM := ⟨_, k.oneM, map_one _⟩
  mulM := by rintro _ _ ⟨_, h₁, rfl⟩ ⟨_, h₂, rfl⟩; exact ⟨_, k.mulM h₁ h₂, map_mul _ _ _⟩
  alpha := by
    rintro _ ⟨_, hx, rfl⟩
    exact ⟨_, k.alpha hx, congrArg GA.Piece.val (φ.comm _).symm⟩
  dlog := by rintro _ ⟨_, hx, rfl⟩; exact ⟨_, k.dlog hx, φ.map_dlog _⟩
  unit hv hi := by
    obtain ⟨u, hu, hk, rfl⟩ := h.image_unit hv hi
    exact ⟨_, k.unit hu hk, φ.map_unit _⟩
  ratio := by
    rintro _ _ he ⟨m, hm, rfl⟩ ⟨n, hn, rfl⟩
    have t : T.redM m = T.redM n := h.res_map (by
      rw [φ.res_red_map, φ.res_red_map]; exact he)
    exact ⟨_, k.ratio t hm hn,
      congrArg (fun x : S.J => ((x : S.deg0) : S)) (φ.map_ratio t)⟩

lemma Hom.Strong.generates (h : φ.Strong)
    {r : Set T} {s : Set T.log.M} {p : Set S} {q : Set S.log.M}
    (hr : p ⊆ φ.f '' r) (hs : q ⊆ φ.map '' s)
    (hp : ∀ x, φ.f x ∈ S.hullR p q)
    (hq : ∀ m, φ.map m ∈ S.hullM p q) :
    T.Generates r s := by
  intro r' s' k u v
  have a := hr.trans (Set.image_mono u)
  have b := hs.trans (Set.image_mono v)
  constructor
  · intro x
    obtain ⟨y, hy, e⟩ := (k.image h).hullR_sub a b (hp x)
    exact h.injective e ▸ hy
  · intro m
    obtain ⟨n, hn, e⟩ := (k.image h).hullM_sub a b (hq m)
    exact h.map_injective e ▸ hn

end

/-! ## Realizing a closed pair as a sub-tray

Present the subring and submonoid as a ring and monoid of a desired
size, then restrict all the structure.
-/

end OAI.NumberTheory.Transcendence.Tray

namespace OAI.NumberTheory.Transcendence.CDGA
universe u
open Function

/-- A stable subring as a CDGA, in any universe. -/
public lemma exists_sub (A : CDGA) (R : Subring A) [Small.{u} R]
    (hs : ∀ x ∈ R, A.sign x ∈ R) (hd : ∀ x ∈ R, A.d x ∈ R) :
    ∃ (B : CDGA.{u}) (i : B.Hom A), i.Embeds ∧ Set.range i.f = R := by
  suffices ∀ (C : Type u) [Ring C] (_ : C ≃+* R),
      ∃ (B : CDGA.{u}) (i : B.Hom A), i.Embeds ∧ Set.range i.f = R from
    this _ (Shrink.ringEquiv R)
  intro C inst e
  let f : C →+* A := R.subtype.comp e.toRingHom
  have inj : Injective f := Subtype.val_injective.comp e.injective
  have hf : Set.range f = R := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact (e x).property
    · intro y hy
      exact ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)⟩
  choose sign hsign using fun x =>
    (show A.sign (f x) ∈ Set.range f by rw [hf]; exact hs _ (e x).property)
  choose d hd' using fun x =>
    (show A.d (f x) ∈ Set.range f by rw [hf]; exact hd _ (e x).property)
  let s : C →+* C := {
    toFun := sign
    map_zero' := inj (by simp [hsign])
    map_one' := inj (by simp [hsign])
    map_add' _ _ := inj (by simp [hsign])
    map_mul' _ _ := inj (by simp [hsign])
  }
  let g : C →+ C := {
    toFun := d
    map_zero' := inj (by simp [hd'])
    map_add' _ _ := inj (by simp [hd'])
  }
  have hsign : ∀ x, f (s x) = _ := hsign
  have hd' : ∀ x, f (g x) = _ := hd'
  let D (i : ℤ) : AddSubgroup C := (A.deg i).comap f
  have mem {i x} : x ∈ D i ↔ f x ∈ A.deg i := Iff.rfl
  let B : CDGA := {
    carrier := C
    deg := D
    sign := s
    sign_sign _ := inj (by simp [hsign])
    one_mem := mem.mpr (by rw [map_one]; exact A.one_mem)
    mul_mem hx hy := mem.mpr (by rw [map_mul]; exact A.mul_mem (mem.mp hx) (mem.mp hy))
    sign_even hi hx := inj (by rw [hsign]; exact A.sign_even hi (mem.mp hx))
    sign_odd hi hx := inj (by rw [hsign, map_neg]; exact A.sign_odd hi (mem.mp hx))
    comm_even hi hx _ := inj (by rw [map_mul, map_mul]; exact A.comm_even hi (mem.mp hx) _)
    comm_odd hi hx _ := inj (by rw [map_mul, map_mul, hsign]; exact A.comm_odd hi (mem.mp hx) _)
    mul_self_odd hi hx := inj (by rw [map_mul, map_zero]; exact A.mul_self_odd hi (mem.mp hx))
    d := g
    d_mem hx := mem.mpr (by rw [hd']; exact A.d_mem (mem.mp hx))
    d_mul _ _ := inj (by simp [hd', hsign, A.d_mul])
    d_sign _ := inj (by simp [hd', hsign])
    d_d _ := inj (by simp [hd'])
  }
  exact ⟨B, ⟨⟨f, fun h => h, hsign⟩, hd'⟩, ⟨inj, fun h => h⟩, hf⟩

end OAI.NumberTheory.Transcendence.CDGA

namespace OAI.NumberTheory.Transcendence.Tray
namespace Closed
universe u
open Function

/-- First recover frame. -/
lemma subframe {T : Tray} {r s} (h : T.Closed r s) (sh : T.Shadows r) [Small.{u} r] :
    ∃ (A : Frame.{u}) (i : A.Hom T.toFrame),
      i.Embeds ∧ (∀ {n x}, i.f x ∈ T.F n → x ∈ A.F n) ∧ Set.range i.f = r := by
  have : Small.{u} h.subring := ‹Small r›
  obtain ⟨B, i, hi, e⟩ := T.toCDGA.exists_sub h.subring (fun _ => h.sign) (fun _ => h.d)
  change Set.range i.f = r at e
  have mem (x) : i.f x ∈ r := e ▸ Set.mem_range_self x
  have lift0 {y : T.deg0} (hy : (y : T) ∈ r) : ∃ x, i.f0 x = y := by
    obtain ⟨x, ex⟩ := e.symm ▸ hy
    exact ⟨⟨x, hi.mem (ex.symm ▸ y.property)⟩, GA.Piece.ext ex⟩
  have k : Frame.Joint (fun _ : Unit => T.toFrame) (fun _ => i) := {
    inj t := hi.injective (t ())
    shadow x := by
      obtain ⟨y, hy, he⟩ := sh (mem x)
      obtain ⟨a, rfl⟩ := lift0 hy
      exact ⟨a, fun _ => T.redTotal_eq.mp (he.trans (T.redTotal_deg0 _).symm)⟩
    dp n x hx := by
      obtain ⟨y, hy⟩ := lift0 (h.dpow n (hx ()) (mem _))
      exact ⟨y, fun _ => hy⟩
  }
  exact ⟨k.frame, k.hom (), hi, fun hx _ => hx, e⟩

end Closed

open Function
variable {S T : Tray}

public lemma Hom.res_map_injective_of_ratio {φ : S.Hom T}
    (hi : Injective φ.map)
    (h : ∀ (m n : S.log.M) (e : T.redM (φ.map m) = T.redM (φ.map n)),
      ∃ δ, φ.j δ = T.ratio e) :
    Injective φ.res.map := by
  intro x y he
  obtain ⟨m, rfl⟩ := S.red_map_surjective x
  obtain ⟨n, rfl⟩ := S.red_map_surjective y
  rw [φ.res_red_map, φ.res_red_map] at he
  obtain ⟨δ, hδ⟩ := h m n he
  rw [red_eq_iff_twist]
  exact ⟨δ, hi (by rw [map_mul, φ.map_twist, hδ]; exact T.ratio_spec he)⟩

universe u

/-- Realize a closed pair as a subtray. -/
public lemma Closed.subtray {r s} (h : T.Closed r s) (sh : T.Shadows r)
    [Small.{u} r] [Small.{u} s] :
    ∃ (S : Tray.{u}) (φ : S.Hom T), φ.Strong ∧ Set.range φ.f = r ∧ Set.range φ.map = s := by
  obtain ⟨A, i, hi, hF, er⟩ := h.subframe sh
  have inj0 := GA.Hom.f0_injective hi.injective
  have mem (x) : i.f x ∈ r := er ▸ Set.mem_range_self x
  have lift0 {y : T.deg0} (hy : (y : T) ∈ r) : ∃ x, i.f0 x = y := by
    obtain ⟨x, ex⟩ := er.symm ▸ hy
    exact ⟨⟨x, hi.mem (ex.symm ▸ y.property)⟩, GA.Piece.ext ex⟩
  have hu : A.UnitOK := by
    intro x hx
    let δ : T.J := i.j ⟨x, hx⟩
    obtain ⟨y, hy⟩ := lift0 (h.inv (δ := δ) (mem x))
    exact IsUnit.of_mul_eq_one y (inj0 (by
      rw [map_mul, map_add, map_one, hy]
      exact T.one_add_mul_inv δ))
  have : Small.{u} h.submonoid := ‹Small s›
  -- Work with an abstract small copy.
  obtain ⟨M, inst, e⟩ :
      ∃ (M : Type u) (_ : CommMonoid M), Nonempty (M ≃* h.submonoid) :=
    ⟨Shrink h.submonoid, inferInstance, ⟨Shrink.mulEquiv⟩⟩
  obtain ⟨e⟩ := e
  let g : M →* T.log.M := h.submonoid.subtype.comp e.toMonoidHom
  have inj : Injective g := Subtype.val_injective.comp e.injective
  have gm (m) : g m ∈ s := (e m).property
  have es : Set.range g = s := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨m, rfl⟩; exact gm m
    · intro n hn; exact ⟨_, congrArg Subtype.val (e.apply_symm_apply ⟨n, hn⟩)⟩
  choose a ha using fun m => lift0 (h.alpha (gm m))
  let P : Prelog A.deg0 := {
    M := M
    α := {
      toFun := a
      map_one' := inj0 (by simp [ha])
      map_mul' _ _ := inj0 (by simp [ha])
    }
  }
  have comm (m : M) : i.f0 (P.α m) = T.log.α (g m) := ha m
  have hp : P.IsLog := by
    intro u
    let v : T.deg0ˣ := Units.map i.f0 u
    obtain ⟨m, hm⟩ : T.isLog.unit v ∈ Set.range g := by
      rw [es]
      exact h.unit (u := v) (mem u.val) (mem u⁻¹.val)
    refine ⟨m, inj0 ?_, fun n hn => inj ?_⟩
    · rw [comm, hm, T.isLog.α_unit]
      rfl
    · rw [hm]
      exact T.isLog.eq_unit (by rw [← comm, hn]; rfl)
  choose d hd using fun m => (show T.dlog (g m) ∈ Set.range i.f by
    rw [er]
    exact h.dlog (gm m))
  let B : Tray := {
    toFrame := A
    unitOK := hu
    log := P
    isLog := hp
    cancel := inj.isCancelMul g (map_mul _)
    dlog := d
    dlog_mem _ := hi.mem (by rw [hd]; exact T.dlog_mem _)
    d_dlog _ := hi.injective (by simp [hd])
    dlog_mul _ _ := hi.injective (by simp [hd])
    d_α _ := hi.injective (by
      rw [i.map_d, i.map_smul, hd, ← i.coe_f0, comm]
      exact T.d_α _)
  }
  let φ : B.Hom T := ⟨i, ⟨g, fun m => (comm m).symm⟩, hd⟩
  refine ⟨B, φ, ⟨hi, hF, inj, ?_⟩, er, es⟩
  apply Hom.res_map_injective_of_ratio inj
  intro m n he
  obtain ⟨x, hx⟩ := lift0 (h.ratio he (gm m) (gm n))
  have t : i.f0 x ∈ T.J := hx.symm ▸ (T.ratio he).property
  exact ⟨⟨x, hF t⟩, Subtype.ext hx⟩

/-- Realize a hull as a small subtray. -/
public lemma subtray_hull (r : Set T) (s : Set T.log.M) (sh : T.Shadows r)
    [Small.{u} r] [Small.{u} s] :
    ∃ (S : Tray.{u}) (φ : S.Hom T), φ.Strong ∧
      Set.range φ.f = T.hullR r s ∧ Set.range φ.map = T.hullM r s := by
  obtain ⟨_, _⟩ := small_hull.{u} T r s
  exact (T.closed_hull r s).subtray (sh.hull s)

end OAI.NumberTheory.Transcendence.Tray
