module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Algebra.Module.ZMod
public import OAI.NumberTheory.Transcendence.Modularity.EC.Hom

/-!
## Tate modules

Elementary theory of the Tate module of an abelian group, and application to
elliptic curves.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

variable (G : Type*) [AddCommGroup G]

/-- Tate module, as compatible sequences of torsion elements. -/
structure TateModule (p : ℕ) where
  ev : ℕ → G
  ev_zero : ev 0 = 0
  step (n : ℕ) : p • ev (n+1) = ev n

namespace TateModule

open Function

def torsion (n : ℕ) : AddSubgroup G where
  carrier := {x | n • x = 0}
  zero_mem' := nsmul_zero _
  add_mem' {x y} hx hy := show n • (x+y) = 0 by rw [smul_add,hx,hy,add_zero]
  neg_mem' {x} hx := show n • -x = 0 by rw [smul_neg,hx,neg_zero]

instance (n : ℕ) : Module (ZMod n) (torsion G n) :=
  AddCommGroup.zmodModule (fun x => Subtype.ext x.2)

variable {G} {H : Type*} [AddCommGroup H] {p : ℕ}

lemma mem_torsion (n : ℕ) (x : G) : x ∈ torsion G n ↔ n • x = 0 := Iff.rfl

def torMap (n : ℕ) (f : G →+ H) : torsion G n →ₗ[ZMod n] torsion H n :=
  ((f.comp (torsion G n).subtype).codRestrict _ (by
    intro x; rw [mem_torsion, AddMonoidHom.comp_apply, ← map_nsmul]
    simp [(mem_torsion _ _).mp x.2])).toZModLinearMap n

@[simp] lemma torMap_apply (n : ℕ) (f : G →+ H) (x) : (torMap n f x : H) = f x := rfl

@[ext] lemma ext {x y : TateModule G p} (h : ∀ n, x.ev n = y.ev n) : x = y := by
  cases x; cases y
  cases funext h
  rfl

attribute [simp] ev_zero

instance : Zero (TateModule G p) := ⟨⟨fun _ => 0, rfl, fun _ => nsmul_zero _⟩⟩

instance : Add (TateModule G p) :=
  ⟨fun x y => ⟨fun n => x.ev n + y.ev n, by simp, fun _ => by rw [smul_add,step,step]⟩⟩

instance : Neg (TateModule G p) :=
  ⟨fun x => ⟨fun n => -x.ev n, by simp, fun _ => by rw [smul_neg,step]⟩⟩

variable (x y : TateModule G p)

@[simp] lemma zero_ev (n) : (0 : TateModule G p).ev n = 0 := rfl
@[simp] lemma add_ev (n) : (x+y).ev n = x.ev n + y.ev n := rfl
@[simp] lemma neg_ev (n) : (-x).ev n = -x.ev n := rfl

instance : AddCommGroup (TateModule G p) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  zero_add _ := ext (by simp)
  add_zero _ := ext (by simp)
  add_assoc _ _ _ := ext (by simp [add_assoc])
  neg_add_cancel _ := ext (by simp)
  add_comm _ _ := ext (by simp [add_comm])

def eval (n : ℕ) : TateModule G p →+ G where
  toFun x := x.ev n
  map_zero' := rfl
  map_add' _ _ := rfl


@[simp] lemma eval_apply (n) : eval n x = x.ev n := rfl

@[simp] lemma sub_ev (n) : (x-y).ev n = x.ev n - y.ev n :=
  map_sub (eval n) ..
@[simp] lemma nsmul_ev (c : ℕ) (n) : (c • x).ev n = c • x.ev n :=
  map_nsmul (eval n) ..
@[simp] lemma zsmul_ev (c : ℤ) (n) : (c • x).ev n = c • x.ev n :=
  map_zsmul (eval n) ..

lemma sum_ev {ι : Type*} (s : Finset ι) (f : ι → TateModule G p) (n) :
    (∑ i ∈ s, f i).ev n = ∑ i ∈ s, (f i).ev n :=
  map_sum (eval n) ..

lemma step_iter (m n : ℕ) : p ^ n • x.ev (m+n) = x.ev m := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,mul_smul,← add_assoc,step,ih]

lemma killed (n : ℕ) : p ^ n • x.ev n = 0 := by simpa using x.step_iter 0 n

def red (n : ℕ) : TateModule G p →+ torsion G (p^n) :=
  (eval n).codRestrict _ fun x => x.killed n

@[simp] lemma red_val (n) : (red n x : G) = x.ev n := rfl


lemma ev_eq_zero_iff (n : ℕ) : x.ev n = 0 ↔ ∃ y, x = p ^ n • y := by
  constructor
  · intro h
    let y : TateModule G p := ⟨fun m => x.ev (n+m), h, fun m => x.step (n+m)⟩
    exact ⟨y, ext fun m => by rw [nsmul_ev]; change _ = _ • x.ev _; rw [add_comm,step_iter]⟩
  · rintro ⟨y,rfl⟩; rw [nsmul_ev,killed]

lemma exists_ev (hp : Surjective (fun z : G => p • z)) (n : ℕ)
    (z : G) (hz : p^n • z = 0) : ∃ x : TateModule G p, x.ev n = z := by
  let v : ℕ → G := Nat.rec z fun _ y => hp y |>.choose
  have vs (m : ℕ) : p • v (m+1) = v m := (hp _).choose_spec
  refine ⟨⟨fun m => p ^ (n-m) • v (m-n), by simpa [v], fun m => ?_⟩, ?_⟩
  · obtain h|h := le_or_gt n m
    · rw [show n-(m+1) = 0 by omega, Nat.sub_eq_zero_of_le h,
        show m+1-n = m-n+1 by omega, pow_zero, one_smul, vs, one_smul]
    · rw [show m+1-n = 0 by omega, show m-n = 0 by omega,
        show n-m = n-(m+1)+1 by omega, pow_succ',mul_smul]
  · simp [v]

lemma red_surjective (hp : Surjective (fun z : G => p • z)) (n) :
    Surjective (red (G := G) (p := p) n) := by
  intro z
  obtain ⟨x,hx⟩ := exists_ev hp n z z.2
  exact ⟨x,Subtype.ext hx⟩

/-! ### Scalar action -/

variable [Fact p.Prime]

open PadicInt (toZModPow)

lemma coe_smul_of_cast (n) (z : ℤ_[p]) (x : torsion G (p^n)) (a : ℕ)
    (ha : (a : ZMod (p^n)) = toZModPow n z) :
    ((toZModPow n z • x : torsion G (p^n)) : G) = a • (x : G) := by
  rw [← ha,Nat.cast_smul_eq_nsmul]; rfl

instance : SMul ℤ_[p] (TateModule G p) where
  smul z x := {
    ev n := (toZModPow n z • red n x : torsion G (p^n))
    ev_zero := by rw [coe_smul_of_cast _ _ _ _ (ZMod.natCast_zmod_val _),red_val,ev_zero,smul_zero]
    step n := by
      let a := (toZModPow (n+1) z).val
      have ha : (a : ZMod (p^(n+1))) = _ := ZMod.natCast_zmod_val _
      have hb : (a : ZMod (p^n)) = toZModPow n z :=
        (map_natCast (ZMod.castHom (pow_dvd_pow p (Nat.le_succ n)) _) a).symm.trans (by
          rw [ha]; exact PadicInt.cast_toZModPow _ _ (Nat.le_succ n) _)
      rw [coe_smul_of_cast _ _ _ _ ha,coe_smul_of_cast _ _ _ _ hb,
        red_val,red_val,smul_comm,step]
  }

lemma red_smul (n : ℕ) (z : ℤ_[p]) :
    red n (z • x) = toZModPow n z • red n x := rfl

omit [Fact p.Prime] in
lemma ext_red {x y : TateModule G p} (h : ∀ n, red n x = red n y) : x = y :=
  ext fun n => congrArg Subtype.val (h n)

instance : Module ℤ_[p] (TateModule G p) where
  one_smul _ := ext_red (by simp [red_smul])
  mul_smul _ _ _ := ext_red (by simp [red_smul,mul_smul])
  smul_add _ _ _ := ext_red (by simp [red_smul])
  smul_zero _ := ext_red (by simp [red_smul])
  add_smul _ _ _ := ext_red (by simp [red_smul,add_smul])
  zero_smul _ := ext_red (by simp [red_smul])

@[simp] lemma smul_ev (n) (z : ℤ_[p]) :
    (z • x).ev n = (toZModPow n z).val • x.ev n :=
  coe_smul_of_cast n z (red n x) _ (ZMod.natCast_zmod_val _)

def redLinear (n) : TateModule G p →ₛₗ[toZModPow (p := p) n] torsion G (p^n) where
  __ := red n
  map_smul' _ x := red_smul x ..

@[simp] lemma redLinear_apply (n) : redLinear n x = red n x := rfl

/-! ### Functoriality -/

variable (p) in
def induced (f : G →+ H) : TateModule G p →ₗ[ℤ_[p]] TateModule H p where
  toFun z :=
    ⟨fun n => f (z.ev n), by simp, fun n => by rw [← map_nsmul,step]⟩
  map_add' _ _ := ext (by simp)
  map_smul' _ _ := ext (by simp)

@[simp] lemma induced_ev (f : G →+ H) (n) :
    (induced p f x).ev n = f (x.ev n) := rfl

lemma red_induced (f : G →+ H) (n) :
    red n (induced p f x) = torMap _ f (red n x) := rfl


lemma induced_injective {f : G →+ H} (hf : Injective f) : Injective (induced p f) :=
  fun _ _ e => ext fun n => hf (congrArg (eval n) e)

lemma induced_bijective_of_torMap {f : G →+ H}
    (hf : ∀ n, Bijective (torMap (p^n) f)) :
    Bijective (induced p f) := by
  constructor
  · intro x y h
    exact ext_red (fun n => (hf n).injective (congrArg (red n) h))
  · intro y
    choose x hx using fun n => (hf n).surjective (red n y)
    have hv (n) : f (x n) = y.ev n := congrArg Subtype.val (hx n)
    refine ⟨⟨fun n => (x n).1, ?_, ?_⟩, ext hv⟩
    · simpa only [pow_zero,one_smul] using (mem_torsion _ _).mp (x 0).2
    · intro n
      have hk : p • (x (n+1) : G) ∈ torsion G (p^n) :=
        (mem_torsion _ _).mpr (by rw [← mul_smul,← pow_succ]; exact (x (n+1)).2)
      exact congrArg Subtype.val (show ⟨_,hk⟩ = x n from (hf n).injective (Subtype.ext (by
        simp [hv,step])))

end TateModule

namespace EC

open TateModule

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

abbrev torsion (E : EC R) (n : ℕ) := TateModule.torsion E.Pt n

abbrev Tate (E : EC R) (p : ℕ) := TateModule E.Pt p


variable {E F G : EC R} (p : ℕ) [Fact p.Prime]

namespace Hom

def tate (f : E.Hom F) : E.Tate p →ₗ[ℤ_[p]] F.Tate p :=
  induced p f.pt

@[simp] lemma tate_ev (f : E.Hom F) (x) (n) :
    (f.tate p x).ev n = f.pt (x.ev n) := rfl

@[simp] lemma tate_zero : (0 : E.Hom F).tate p = 0 :=
  LinearMap.ext fun _ => TateModule.ext (by simp)

@[simp] lemma tate_add (f g : E.Hom F) :
    (f + g).tate p = f.tate p + g.tate p :=
  LinearMap.ext fun _ => TateModule.ext (by simp)

@[simp] lemma tate_one : (1 : E.End).tate p = 1 :=
  LinearMap.ext fun _ => TateModule.ext (by simp)

lemma tate_comp (g : F.Hom G) (f : E.Hom F) :
    (g.comp f).tate p = (g.tate p).comp (f.tate p) :=
  LinearMap.ext fun _ => TateModule.ext (by simp)

@[simp] lemma tate_mul (f g : E.End) :
    (f * g).tate p = f.tate p * g.tate p := tate_comp ..

def tateAdd : E.Hom F →+ (E.Tate p →ₗ[ℤ_[p]] F.Tate p) where
  toFun := tate p
  map_zero' := tate_zero p
  map_add' := tate_add p

def tateRing : E.End →+* Module.End ℤ_[p] (E.Tate p) where
  __ := tateAdd p
  map_one' := tate_one p
  map_mul' := tate_mul p


@[simp] lemma tateAdd_apply (f : E.Hom F) : tateAdd p f = f.tate p := rfl
@[simp] lemma tateRing_apply (f : E.End) : tateRing p f = f.tate p := rfl

@[simp] lemma tate_neg (f : E.Hom F) : (-f).tate p = -f.tate p :=
  _root_.map_neg (tateAdd p) f
@[simp] lemma tate_sub (f g : E.Hom F) :
    (f-g).tate p = f.tate p - g.tate p :=
  _root_.map_sub (tateAdd p) f g
@[simp] lemma tate_nsmul (n : ℕ) (f : E.Hom F) :
    (n • f).tate p = n • f.tate p :=
  _root_.map_nsmul (tateAdd p) n f
@[simp] lemma tate_zsmul (n : ℤ) (f : E.Hom F) :
    (n • f).tate p = n • f.tate p :=
  _root_.map_zsmul (tateAdd p) n f
@[simp] lemma tate_pow (n : ℕ) (f : E.End) : (f^n).tate p = f.tate p ^ n :=
  _root_.map_pow (tateRing p) f n
@[simp] lemma tate_natCast (n : ℕ) : (n : E.End).tate p = n :=
  _root_.map_natCast (tateRing p) n
@[simp] lemma tate_intCast (n : ℤ) : (n : E.End).tate p = n :=
  _root_.map_intCast (tateRing p) n
@[simp] lemma tate_ofNat (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : E.End).tate p = ofNat(n) :=
  tate_natCast p n

end Hom

variable (E)


def mapTate (i : R →+* S) : E.Tate p →ₗ[ℤ_[p]] (E.map i).Tate p :=
  induced p (E.mapPt i)

def mapToTate (i : R →+* S) {E'} (h : E.map i = E') :
    E.Tate p →ₗ[ℤ_[p]] E'.Tate p :=
  induced p (E.mapToPt i h)

@[simp] lemma mapTate_ev (i : R →+* S) (x) (n) :
    (E.mapTate p i x).ev n = (x.ev n).map i := rfl

@[simp] lemma mapToTate_ev (i : R →+* S) {E'} (h : E.map i = E') (x) (n) :
    (E.mapToTate p i h x).ev n = (x.ev n).mapTo i h := rfl

lemma mapToTate_refl (i : R →+* S) : E.mapToTate p i rfl = E.mapTate p i := rfl

lemma mapTate_id (x) : E.mapTate p (RingHom.id _) x = x :=
  TateModule.ext fun _ => Pt.map_id _

lemma mapToTate_id (x) : E.mapToTate p (RingHom.id _) rfl x = x := mapTate_id ..

lemma mapTate_mapTate (i : R →+* S) (j : S →+* T) (x) :
    (E.map i).mapTate p j (E.mapTate p i x) = E.mapTate p (j.comp i) x :=
  TateModule.ext fun _ => Pt.map_map ..


lemma mapToTate_mapToTate (i : R →+* S) {E'} (h : E.map i = E')
    (j : S →+* T) {E''} (h' : E'.map j = E'') (x) :
    E'.mapToTate p j h' (E.mapToTate p i h x) =
      E.mapToTate p (j.comp i) (by rw [← h',← h]; rfl) x := by
  subst E' E''
  exact mapTate_mapTate ..

lemma mapTate_injective {i : R →+* S} (hi : Function.Injective i) :
    Function.Injective (E.mapTate p i) :=
  induced_injective (f := E.mapPt i) (Pt.map_injective hi)

lemma mapToTate_injective {i : R →+* S} (hi : Function.Injective i) {E'}
    (h : E.map i = E') :
    Function.Injective (E.mapToTate p i h) := by
  subst E'; exact mapTate_injective E p hi

variable {E}

lemma Hom.mapTate_tate (f : E.Hom F) (i : R →+* S) (x) :
    F.mapTate p i (f.tate p x) = (f.map i).tate p (E.mapTate p i x) :=
  TateModule.ext fun _ => Hom.map_pt' ..

lemma Hom.mapToTate_tate (f : E.Hom F) (i : R →+* S)
    {E' F'} (hE : E.map i = E') (hF : F.map i = F') (x) :
    F.mapToTate p i hF (f.tate p x) = (f.mapTo i hE hF).tate p (E.mapToTate p i hE x) :=
  TateModule.ext fun _ => Hom.mapTo_pt ..

end EC
end OAI.NumberTheory.Transcendence.Modularity
