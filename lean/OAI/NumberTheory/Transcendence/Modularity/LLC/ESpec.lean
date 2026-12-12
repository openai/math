module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.BSS
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CBridge
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TH
public import OAI.NumberTheory.Transcendence.Modularity.LLC.EMazur
public import OAI.NumberTheory.Transcendence.Modularity.LLC.LgKsup
import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBinary


@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Arith Arith.Local

variable (p q : Nat.Primes)

/-- Function system at depth one at q. -/
abbrev ssFunSys : DSys.{0} q 1 where
  V m := SS q m → ℂ
  act h :=
    { toFun := fun f x => f (x.move h)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  act_K m _ hg := LinearMap.ext fun f => funext fun x => congrArg f
    ((x.move_eq _ (Dom.one le_rfl) (by rw [mul_one]; exact inv_mem hg)).trans x.move_id)
  act_mul hg hh := LinearMap.ext fun f => funext fun x => congrArg f (x.move_move hg hh).symm

/-- Functions on SS, as a representation away from q. -/
abbrev SSFuncs : Rep ℂ (GLAd.Away {q}) :=
  (ssFunSys q).colim.pull (MonoidHom.inl _ _)

lemma ssFun_incl_injective (m) : Function.Injective ((ssFunSys q).incl m) :=
  (ssFunSys q).incl_injective fun {n} h _ _ e => funext fun y => by
    obtain ⟨x,rfl⟩ := SS.move_surjective (.one h) y
    exact congrFun e x

lemma SSFuncs_incl (g : GLAd.Away {q}) {m n : DLvl q 1} (h : Dom m n g) (f) :
    (SSFuncs q).ρ g ((ssFunSys q).incl m f) =
      (ssFunSys q).incl n (fun x => f (x.move h)) :=
  (ssFunSys q).ρ_away_incl g h f

abbrev HAway : Rep ℂ (GLAd.Away {q}) :=
  (H p).pull ((MonoidHom.inl _ _).comp (GLAd.Away {q}).subtype)

abbrev HK : Rep ℂ (GLq.K q) :=
  (H p).pull ((MonoidHom.inl _ _).comp ((GLAd.single q).comp (GLq.K q).subtype))

def Inertial (x : H p) : Prop :=
  ∀ σ ∈ inertia q, (H p).ρ (1, loc q σ) x = x

def IwFixed (x : H p) : Prop :=
  ∀ g ∈ GLq.I q, (H p).ρ (GLAd.single q g, 1) x = x

def Spherical (x : H p) : Prop :=
  ∀ g ∈ GLq.K q, (H p).ρ (GLAd.single q g, 1) x = x

structure ResLaw : Prop where
  /-- SS graph classes. -/
  graph {V : Rep.{0} ℂ (GLAd.Away {q})} (hi : V.IsIrred)
    (hn : ∃ x y, ¬Commute (V.ρ x) (V.ρ y)) :
    Nontrivial (V.Hom' (SSFuncs q)) →
    ∃ f : V.Hom' (HAway p q), f ≠ 0 ∧
      ∀ x, Inertial p q (f x) ∧ IwFixed p q (f x)

  /-- Frobenius action if no spherical classes from V. -/
  fricke {V : Rep.{0} ℂ (GLAd.Away {q})} (hi : V.IsIrred)
    (hn : ∃ x y, ¬Commute (V.ρ x) (V.ρ y))
    (hs : ∀ g : V.Hom' (HAway p q), (∀ x, Spherical p q (g x)) → g = 0)
    (f : V.Hom' (HAway p q))
    (hf : ∀ x, Inertial p q (f x) ∧ IwFixed p q (f x)) (x) :
    (H p).ρ (1, FrobQ q) (f x) =
      -(q.val • (H p).ρ (GLAd.single q (GLq.W q), 1) (f x))
  /-- Absence of inertial cuspidal vectors. -/
  ksup (x : H p) : x ∈ Ksup (HK p q) → Inertial p q x → x = 0
  /-- Mazur data at finite coefficients. -/
  mazur {P : GalPat p} : P.Cmp → Nonempty (MazurData (mazurPar (ZMod p) P.mod q))

def ResKit : Prop := ∀ p q, q ≠ p → ResLaw p q

lemma HasMazur.of_cmp {p} (h : ResKit) {P : GalPat p} (C : P.Cmp) :
    HasMazur p P.mod :=
  fun q hq => (h p q hq).mazur C

/-! ## Moving from level laws to the limit -/

namespace Residue

variable {q}
variable {R : Type*} [CommRing R]

/-- Graph classes at finite levels. -/
structure GraphData (A : MazurAmbient R q) where
  cl (m : DLvl q 1) : (SS q m → R) →ₗ[R] A.V m
  fixed {m} (f) : A.Fixed (cl m f)
  pull {m n : DLvl q 1} {g} (h : Dom m n g) (hg : g q = 1) (f) :
    A.pull h (cl m f) = cl n (fun x => f (x.move h))
  kernel {m n : DLvl q 1} {g} (h : Dom m n g)
    (ha : angle m g = 1) (f) (hf : cl m f = 0) (x : SS q n) :
    f (x.move h) = f (x.move (.one h.le))

/-- A compatible realization of H by level invariants. -/
structure Includes (A : MazurAmbient ℂ q) where
  i (m) : A.V m →ₗ[ℂ] H p
  pull {m n g} (h : Dom m n g) (x) :
    (H p).ρ (g,1) (i m x) = i n (A.pull h x)
  gal (m σ x) : (H p).ρ (1, loc q σ) (i m x) = i m (A.gal m σ x)
  inj (m) : Function.Injective (i m)
  range (m) : (i m).range = ((H p).pull (MonoidHom.inl _ _)).Fixed (K m)

variable {p} {A : MazurAmbient ℂ q}

namespace Includes

variable (I : Includes p A)

lemma inertial_iff (m x) :
    Inertial p q (I.i m x) ↔ ∀ σ ∈ inertia q, A.gal m σ x = x :=
  forall₂_congr fun σ _ => by rw [I.gal, (I.inj m).eq_iff]

lemma fixed_iff (m x) : Inertial p q (I.i m x) ∧ IwFixed p q (I.i m x) ↔ A.Fixed x := by
  rw [inertial_iff]
  constructor
  · rintro ⟨hi, hw⟩
    exact ⟨hi, fun g hg => I.inj m ((I.pull _ x).symm.trans (hw g hg))⟩
  · intro h
    exact ⟨h.inertia, fun g hg => (I.pull _ x).trans (congrArg _ (h.iw g hg))⟩

lemma spherical (m : DLvl q 0) (x) : Spherical p q (I.i m x) := by
  intro g hg
  exact (Rep.mem_Fixed _).mp ((I.range m).le ⟨x,rfl⟩) (GLAd.single q g)
    (by rwa [single_mem_K, m.depth, GLq.Kp_zero])

lemma exists_depth (d) (x : H p)
    (h : ∀ g ∈ GLq.Kp q d, (H p).ρ (GLAd.single q g, 1) x = x) :
    ∃ m : DLvl q d, ∃ y, I.i m y = x := by
  obtain ⟨m, hm⟩ := exists_fixed_depth (H_smooth p) x ((Rep.mem_Fixed _).mpr h)
  exact ⟨m, (I.range m).ge hm⟩

lemma one {m n} (h : m ≤ n) (x) :
    I.i n (A.pull (.one h) x) = I.i m x :=
  (I.pull (.one h) x).symm.trans (show (H p).ρ 1 _ = _ by rw [map_one]; rfl)

lemma away {m n} (g : GLAd.Away {q}) (h : Dom m n g) (x) :
    I.i n (A.pull h x) = (HAway p q).ρ g (I.i m x) :=
  (I.pull h x).symm

lemma atq (g : GLAd.Away {q}) : g.val q = 1 := by simp [GLAd.Away]

lemma dom (g : GLAd.Away {q}) (m : DLvl q 1) :
    ∃ n : DLvl q 1, Dom m n g :=
  (m.eventually_dom (atq g ▸ one_mem _)).exists

variable {V : Rep.{0} ℂ (GLAd.Away {q})}

/-- Get a commutator variation. -/
lemma noncomm (hn : ∃ x y, ¬Commute (V.ρ x) (V.ρ y)) :
    ∃ g x, V.ρ g x - x ≠ 0 ∧ ∀ m : DLvl q 1, angle m g = 1 := by
  obtain ⟨a,b,hn⟩ := hn
  let g := a*b*(b*a)⁻¹
  have : V.ρ g * V.ρ (b*a) = V.ρ a * V.ρ b := by
    rw [← map_mul, show g * (b*a) = a*b from inv_mul_cancel_right _ _, map_mul]
  obtain ⟨x,hx⟩ : ∃ x, V.ρ g x ≠ x := by
    by_contra! hh
    rw [show V.ρ g = 1 from LinearMap.ext hh, one_mul, map_mul] at this
    exact hn this.symm

  refine ⟨g,x,sub_ne_zero.mpr hx, fun m => ?_⟩
  change angle m (a.val*b.val*(b.val*a.val)⁻¹) = _
  simp only [map_mul, map_inv]
  rw [mul_comm ((angle m) a) _, mul_inv_cancel]

section

variable (δ : GraphData A)

def graphLim : (SSFuncs q).Hom' (HAway p q) where
  toLinearMap := (ssFunSys q).lift (fun m => I.i m ∘ₗ δ.cl m) (fun {m n} h x => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← I.one (show m ≤ n from h) (δ.cl m x),
      δ.pull (.one h) rfl]
    rfl)
  isIntertwining' g := LinearMap.ext fun x => by
    obtain ⟨m,x,rfl⟩ := (ssFunSys q).exists_incl x
    obtain ⟨n,h⟩ := dom g m
    rw [LinearMap.comp_apply, SSFuncs_incl q g h, (ssFunSys q).lift_incl,
      LinearMap.comp_apply, LinearMap.comp_apply, (ssFunSys q).lift_incl, LinearMap.comp_apply,
      ← δ.pull h (atq g), I.away g]

lemma graphLim_fixed (x) : Inertial p q (I.graphLim δ x) ∧ IwFixed p q (I.graphLim δ x) := by
  obtain ⟨m,x,rfl⟩ := (ssFunSys q).exists_incl x
  exact (I.fixed_iff _ _).mpr (δ.fixed x)

lemma graphLim_ker (x) (hx : I.graphLim δ x = 0) (g : GLAd.Away {q})
    (hg : ∀ m : DLvl q 1, angle m g = 1) :
    (SSFuncs q).ρ g x = x := by
  obtain ⟨m,x,rfl⟩ := (ssFunSys q).exists_incl x
  have hδ : δ.cl m x = 0 := I.inj m (hx.trans (map_zero _).symm)

  obtain ⟨n,h⟩ := dom g m
  rw [SSFuncs_incl q g h]
  exact (congrArg ((ssFunSys q).incl n) (funext (δ.kernel h (hg m) x hδ))).trans
    ((ssFunSys q).incl_push (show m ≤ n from h.le) x)

include I δ in
lemma graph (hi : V.IsIrred) (hn : ∃ x y, ¬Commute (V.ρ x) (V.ρ y))
    (he : Nontrivial (V.Hom' (SSFuncs q))) :
    ∃ f : V.Hom' (HAway p q), f ≠ 0 ∧
      ∀ x, Inertial p q (f x) ∧ IwFixed p q (f x) := by
  obtain ⟨f,hf⟩ := exists_ne (0 : V.Hom' (SSFuncs q))
  refine ⟨(I.graphLim δ).comp' f, ?_, fun x => I.graphLim_fixed δ (f x)⟩
  intro e
  obtain ⟨g,x,hx,hg⟩ := noncomm hn
  have h := I.graphLim_ker δ (f x) (DFunLike.congr_fun e x) g hg
  rw [← f.isIntertwining] at h
  have : V.ρ.IsIrreducible := hi
  exact hx (sub_eq_zero.mpr (((Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf) h))

end

variable (M : MazurData A)

open Filter

/-- Graph of the partial paired restriction, on a level. -/
def Rel (m : DLvl q 1) : Submodule ℂ (H p × (Fin 2 → H p)) :=
  (M.graph m).map <|
    (I.i m).prodMap
      { toFun := fun y j => I.i m.low (y j)
        map_add' := fun _ _ => funext fun _ => map_add ..
        map_smul' := fun _ _ => funext fun _ => map_smul .. }

lemma mem_rel (m x y) :
    (x,y) ∈ I.Rel M m ↔
      ∃ a b, (a,b) ∈ M.graph m ∧ I.i m a = x ∧ (fun j => I.i m.low (b j)) = y := by
  simp only [Rel, Submodule.mem_map, Prod.exists, Prod.ext_iff]
  rfl

lemma rel_mono : Monotone (I.Rel M) := by
  rintro m n h ⟨x,y⟩
  rw [mem_rel, mem_rel]
  rintro ⟨a,b,hab,rfl,rfl⟩
  exact ⟨_,_,M.pull_graph (.one h) rfl hab,I.one h a,funext fun _ => I.one (DLvl.low_mono h) _⟩

def Rall : Submodule ℂ (H p × (Fin 2 → H p)) := ⨆ m, I.Rel M m

lemma mem_all (x y) :
    (x,y) ∈ I.Rall M ↔
      ∃ m a b, (a,b) ∈ M.graph m ∧ I.i m a = x ∧ (fun j => I.i m.low (b j)) = y := by
  rw [Rall, Submodule.mem_iSup_of_directed _ (I.rel_mono M).directed_le]
  exact exists_congr fun _ => I.mem_rel M _ _ _

lemma unique_zero {y} (h : (0,y) ∈ I.Rall M) : y = 0 := by
  obtain ⟨m,a,b,hab,ha,rfl⟩ := (I.mem_all M _ _).mp h
  obtain rfl := I.inj m (ha.trans (map_zero _).symm)
  rw [M.unique hab]
  funext _
  exact map_zero _

lemma unique {x y z} (hy : (x,y) ∈ I.Rall M) (hz : (x,z) ∈ I.Rall M) :
    y = z :=
  sub_eq_zero.mp (I.unique_zero M (by simpa using sub_mem hy hz))

lemma act {x y} (h : (x,y) ∈ I.Rall M) (g : GLAd.Away {q}) :
    ((HAway p q).ρ g x, fun j => (HAway p q).ρ g (y j)) ∈ I.Rall M := by
  obtain ⟨m,a,b,hab,rfl,rfl⟩ := (I.mem_all M _ _).mp h
  obtain ⟨n,d⟩ := dom g m
  exact (I.mem_all M _ _).mpr
    ⟨n, _, _, M.pull_graph d (atq g) hab, I.away g d _, funext fun _ => I.away g _ _⟩

lemma variation (g : GLAd.Away {q}) (hg : ∀ m : DLvl q 1, angle m g = 1)
    (x) (hx : Inertial p q x ∧ IwFixed p q x) :
    ∃ y, ((HAway p q).ρ g x - x,y) ∈ I.Rall M := by
  obtain ⟨m,x,rfl⟩ := I.exists_depth 1 x (fun k hk => hx.2 k (GLq.Kp_le_K0 _ _ hk))
  obtain ⟨n,h⟩ := dom g m
  obtain ⟨y,hy⟩ := M.variation_graph h (atq g) (hg m) ((I.fixed_iff m x).mp hx)
  exact ⟨_, (I.mem_all M _ _).mpr ⟨_,_,_,hy, by rw [map_sub, I.away g h, I.one h.le], rfl⟩⟩

lemma frob {x} (h : (x,0) ∈ I.Rall M) :
    (H p).ρ (1, FrobQ q) x = -(q.val • (H p).ρ (GLAd.single q (GLq.W q), 1) x) := by
  obtain ⟨m,a,b,hab,rfl,hb⟩ := (I.mem_all M _ _).mp h
  have : b = 0 := funext fun j => I.inj m.low <| (congrFun hb j).trans (map_zero _).symm
  rw [this] at hab
  have he := congrArg (I.i _) (M.fricke_graph hab)
  rw [← I.pull (m.dom_fricke one_lt_two).inv, ← I.gal,
    map_neg, map_nsmul, I.one (m.le_setDepth one_lt_two.le)] at he
  apply_fun (H p).ρ (GLAd.single q (GLq.W q), 1) at he
  rw [← Module.End.mul_apply, ← map_mul] at he
  rw [show ((GLAd.single q (GLq.W q), (1:GQ)) * ((GLAd.single q (GLq.W q))⁻¹, (1:GQ))) = 1 by
      ext : 1 <;> simp, map_one, Module.End.one_apply, map_neg, map_nsmul] at he
  exact he

include I M in
lemma fricke (hi : V.IsIrred)
    (hn : ∃ x y, ¬Commute (V.ρ x) (V.ρ y))
    (hs : ∀ g : V.Hom' (HAway p q), (∀ x, Spherical p q (g x)) → g = 0)
    (f : V.Hom' (HAway p q))
    (hf : ∀ x, Inertial p q (f x) ∧ IwFixed p q (f x)) (x) :
    (H p).ρ (1, FrobQ q) (f x) =
      -(q.val • (H p).ρ (GLAd.single q (GLq.W q), 1) (f x)) := by
  have lift (w) : ∃ y, (f w,y) ∈ I.Rall M := by
    obtain ⟨g,z,hz,hg⟩ := noncomm hn
    obtain ⟨y, hy⟩ := I.variation M g hg _ (hf z)
    rw [← f.isIntertwining, ← map_sub] at hy
    refine Rep.ProductPf.orbit_induction hi hz (fun w => ∃ y, (f w,y) ∈ I.Rall M)
      ⟨0, by rw [map_zero]; exact zero_mem _⟩ ?_ ?_ w
    · rintro a b ⟨_,ha⟩ ⟨_,hb⟩
      rw [map_add]
      exact ⟨_, add_mem ha hb⟩
    · intro c h
      rw [map_smul, f.isIntertwining]
      exact ⟨_, Submodule.smul_mem _ _ (I.act M hy h)⟩
  choose r hr using lift
  have ra (w z) : r (w + z) = r w + r z :=
    I.unique M (hr _) (by rw [map_add]; exact add_mem (hr w) (hr z))

  have rs (c : ℂ) (w) : r (c • w) = c • r w :=
    I.unique M (hr _) (by rw [map_smul]; exact Submodule.smul_mem _ _ (hr w))
  have rt (g w) : r (V.ρ g w) = fun j => (HAway p q).ρ g (r w j) :=
    I.unique M (hr _) (by rw [f.isIntertwining]; exact I.act M (hr w) g)
  have hx : r x = 0 := by
    funext j
    let L : V.Hom' (HAway p q) :=
      { toFun := fun w => r w j
        map_add' := fun w z => congrFun (ra w z) j
        map_smul' := fun c w => congrFun (rs c w) j
        isIntertwining' := fun g => LinearMap.ext fun w => congrFun (rt g w) j }
    refine DFunLike.congr_fun (hs L (fun w => ?_)) x
    obtain ⟨m,_,b,_,_,hb⟩ := (I.mem_all M _ _).mp (hr w)
    simpa only [show L w = I.i m.low (b j) from congrFun hb.symm j] using I.spherical m.low (b j)
  exact I.frob M (hx ▸ hr x)

end Includes
end Residue

end OAI.NumberTheory.Transcendence.Modularity.LLC
