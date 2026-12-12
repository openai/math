module

public import Mathlib.GroupTheory.NoncommCoprod
public import OAI.NumberTheory.Transcendence.Modularity.LLC.CDom
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmDefs
public import Mathlib.Algebra.Colimit.DirectLimit


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC

open Filter Function Topology

/-- Indexing set of levels. -/
class LvlIndex (I : Type) [SemilatticeSup I] where
  lvl : I → Lvl
  mono : Monotone lvl

open LvlIndex

/-- Admissible group. -/
class LvlGroup (I : Type) [SemilatticeSup I] [LvlIndex I]
    (G : outParam Type) [Group G] [TopologicalSpace G] where
  embed : G →* GLAd
  cont : Continuous embed
  eventual (i : I) (g : G) : ∀ᶠ j : I in atTop, Dom (lvl i) (lvl j) (embed g)

@[reducible] instance : LvlIndex Lvl where
  lvl := id
  mono := monotone_id

@[reducible] instance : LvlGroup Lvl GLAd where
  embed := MonoidHom.id _
  cont := continuous_id
  eventual := eventually_dom

open LvlGroup

universe u v

variable {I : Type} [SemilatticeSup I] [LvlIndex I]

/-- A directed system with adelic transition actions. -/
structure MovSys (I : Type) [SemilatticeSup I] [LvlIndex I] where
  V : I → Type u
  [add : ∀ i, AddCommGroup (V i)]
  [mod : ∀ i, Module ℂ (V i)]
  act {i j : I} {g : GLAd} (h : Dom (lvl i) (lvl j) g) : V i →ₗ[ℂ] V j
  act_K (i : I) {g} (hg : g ∈ K (lvl i)) :
    act (i := i) (j := i) (.k _ (K_le _ hg)) = .id
  act_mul {i j k : I} {g h} (hg : Dom (lvl j) (lvl k) g)
      (hh : Dom (lvl i) (lvl j) h) :
    act (hg.mul hh) = act hg ∘ₗ act hh

attribute [instance] MovSys.add MovSys.mod

namespace MovSys

variable (s : MovSys I) {i j k : I} {g h : GLAd}

lemma act_mul_of_eq {u} (hg : Dom (lvl j) (lvl k) g) (hh : Dom (lvl i) (lvl j) h)
    (hu : Dom (lvl i) (lvl k) u) (eq : u = g * h) :
    s.act hu = s.act hg ∘ₗ s.act hh := eq ▸ s.act_mul hg hh

lemma act_congr (hg : Dom (lvl i) (lvl j) g) (hh : Dom (lvl i) (lvl j) h)
    (e : g⁻¹ * h ∈ K (lvl i)) :
    s.act hg = s.act hh := by
  rw [s.act_mul_of_eq hg (.k _ (K_le _ e)) hh (by group), s.act_K i e, LinearMap.comp_id]

/-- Transition maps ignoring frame changes. -/
def push (hij : i ≤ j) : s.V i →ₗ[ℂ] s.V j :=
  s.act (.one (LvlIndex.mono hij))

@[simp] lemma push_self (i : I) : s.push (le_refl i) = .id := s.act_K _ (one_mem _)

@[simp] lemma push_push (hjk : j ≤ k) (hij : i ≤ j) (x : s.V i) :
    s.push hjk (s.push hij x) = s.push (hij.trans hjk) x := by
  unfold push
  rw [← LinearMap.comp_apply]
  congr 1
  exact (s.act_mul_of_eq _ _ _ (by simp)).symm

@[simp] lemma act_push (hg : Dom (lvl j) (lvl k) g) (hij : i ≤ j) (x : s.V i) :
    s.act hg (s.push hij x) = s.act (hg.mono_left (LvlIndex.mono hij)) x := by
  unfold push
  rw [← LinearMap.comp_apply]
  congr 1
  exact (s.act_mul_of_eq _ _ _ (by simp)).symm

@[simp] lemma push_act (hjk : j ≤ k) (hg : Dom (lvl i) (lvl j) g) (x : s.V i) :
    s.push hjk (s.act hg x) = s.act (hg.mono_right (LvlIndex.mono hjk)) x := by
  unfold push
  rw [← LinearMap.comp_apply]
  congr 1
  exact (s.act_mul_of_eq _ _ _ (by simp)).symm

instance : DirectedSystem s.V (fun _ _ h => s.push h) where
  map_self := by simp
  map_map := by simp

variable [Nonempty I]

def Col := DirectLimit s.V (fun _ _ h => s.push h)

instance : AddCommGroup s.Col := by unfold Col; infer_instance
instance : Module ℂ s.Col := DirectLimit.instModule (G := s.V) (f := fun _ _ h => s.push h)

def incl (i : I) : s.V i →ₗ[ℂ] s.Col :=
  DirectLimit.Module.of ℂ I s.V (fun _ _ h => s.push h) i

lemma exists_incl (x : s.Col) : ∃ i y, s.incl i y = x :=
  DirectLimit.induction (fun _ _ h => s.push h) (C := fun x => ∃ i y, s.incl i y = x)
    (fun i y => ⟨i, y, rfl⟩) x

@[simp] lemma incl_push (hij : i ≤ j) (x : s.V i) :
    s.incl j (s.push hij x) = s.incl i x :=
  DirectLimit.Module.of_f ..

lemma incl_eq (x : s.V i) (y : s.V j) :
    s.incl i x = s.incl j y ↔ ∃ (k : I) (h : i ≤ k) (h' : j ≤ k), s.push h x = s.push h' y :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

lemma incl_eq_zero (x : s.V i) :
    s.incl i x = 0 ↔ ∃ (k : I) (h : i ≤ k), s.push h x = 0 := by
  rw [← map_zero (s.incl i), s.incl_eq]
  simp

lemma incl_injective (h : ∀ {j} (hij : i ≤ j), Injective (s.push hij)) :
    Injective (s.incl i) := by
  intro x y e
  obtain ⟨j, h', _, e⟩ := (s.incl_eq ..).mp e
  exact h h' e

lemma eventually_exists_incl (x : s.Col) :
    ∀ᶠ i in atTop, ∃ y, s.incl i y = x := by
  obtain ⟨j, y, rfl⟩ := s.exists_incl x
  filter_upwards [eventually_ge_atTop j] with i h using ⟨_, s.incl_push h y⟩

section
variable {M : Type*} [AddCommGroup M] [Module ℂ M] (f : ∀ i, s.V i →ₗ[ℂ] M)
  (hf : ∀ {i j : I} (h : i ≤ j) (x : s.V i), f j (s.push h x) = f i x)

def lift : s.Col →ₗ[ℂ] M :=
  DirectLimit.Module.lift _ _ _ (fun _ _ h => s.push h) f (fun _ _ => hf)

@[simp] lemma lift_incl (x : s.V i) : s.lift f hf (s.incl i x) = f i x := rfl

lemma hom_ext {u v : s.Col →ₗ[ℂ] M} (h : ∀ i x, u (s.incl i x) = v (s.incl i x)) :
    u = v := by
  ext x
  obtain ⟨i, x, rfl⟩ := s.exists_incl x
  exact h i x

end

lemma incl_act_eq (h : Dom (lvl i) (lvl j) g) (h' : Dom (lvl i) (lvl k) g)
    (x : s.V i) :
    s.incl j (s.act h x) = s.incl k (s.act h' x) :=
  (s.incl_eq ..).mpr ⟨j ⊔ k, le_sup_left, le_sup_right, by rw [push_act, push_act]⟩

variable {G : Type} [Group G] [TopologicalSpace G] [LvlGroup I G]

lemma exists_action (g : G) : ∃ f : s.Col →ₗ[ℂ] s.Col,
    ∀ {i j : I} (h : Dom (lvl i) (lvl j) (embed I g)) (x : s.V i),
      f (s.incl i x) = s.incl j (s.act h x) := by
  choose j hj using fun i : I => (eventual i g).exists
  let f i := s.incl (j i) ∘ₗ s.act (hj i)
  refine ⟨s.lift f ?_, fun {i k} h x => ?_⟩
  · intro i k h x
    dsimp only [f, LinearMap.comp_apply]
    rw [act_push, incl_act_eq s _ (hj i)]
  · exact s.incl_act_eq (hj i) h x

def action (g : G) := (s.exists_action g).choose

lemma action_incl (g : G) (h : Dom (lvl i) (lvl j) (embed I g)) (x : s.V i) :
    s.action g (s.incl i x) = s.incl j (s.act h x) :=
  (s.exists_action g).choose_spec h x

lemma action_incl_K (g : G) (h : embed I g ∈ K (lvl i)) (x : s.V i) :
    s.action g (s.incl i x) = s.incl i x := by
  rw [s.action_incl g (.k _ (K_le _ h)), s.act_K i h, LinearMap.id_apply]

def rep : Representation ℂ G s.Col where
  toFun := s.action
  map_one' := s.hom_ext fun _ x => s.action_incl_K 1 (by simp) x
  map_mul' g h := by
    apply s.hom_ext
    intro i x
    obtain ⟨j, hj⟩ := (eventual i h).exists
    obtain ⟨k, hk⟩ := (eventual j g).exists
    have hm : Dom (lvl i) (lvl k) (embed I (g * h)) := by
      rw [map_mul]; exact hk.mul hj
    rw [s.action_incl _ hm, Module.End.mul_apply, s.action_incl h hj,
      s.action_incl g hk, s.act_mul_of_eq hk hj hm (map_mul ..), LinearMap.comp_apply]

/-- Smooth representation on the direct limit. -/
abbrev colim : Rep ℂ G := .of s.rep

lemma ρ_incl (g : G) (h : Dom (lvl i) (lvl j) (embed I g)) (x : s.V i) :
    s.colim.ρ g (s.incl i x) = s.incl j (s.act h x) :=
  s.action_incl g h x

lemma ρ_incl_K (g : G) (h : embed I g ∈ K (lvl i)) (x : s.V i) :
    s.colim.ρ g (s.incl i x) = s.incl i x :=
  s.action_incl_K g h x

lemma smooth : s.colim.IsSmooth := by
  intro v
  obtain ⟨i, x, rfl⟩ := s.exists_incl v
  have h : ∀ᶠ g : G in 𝓝 1, embed I g ∈ K (lvl i) :=
    (cont (I := I)).continuousAt.eventually (by rw [map_one]; exact (K_co _).nhds)
  exact h.mono fun g hg => s.ρ_incl_K g hg x

section
variable {T : Rep ℂ G}
  (f : ∀ i, s.V i →ₗ[ℂ] T)
  (hf : ∀ {i j : I} (g : G) (h : Dom (lvl i) (lvl j) (embed I g)) (x : s.V i),
    f j (s.act h x) = T.ρ g (f i x))

omit [Nonempty I] in
include hf in
lemma cocone {i j : I} (h : i ≤ j) (x : s.V i) : f j (s.push h x) = f i x := by
  have h' : Dom (lvl i) (lvl j) (embed I (1 : G)) := by
    rw [map_one]; exact .one (LvlIndex.mono h)
  have : s.push h = s.act h' := s.act_congr _ _ (by simp)
  rw [this, hf, map_one, Module.End.one_apply]

/-- Lift into a representation. -/
def inter : s.colim.Hom' T where
  toLinearMap := s.lift f (s.cocone f hf)
  isIntertwining' g := by
    apply s.hom_ext
    intro i x
    obtain ⟨j, h⟩ := (eventual i g).exists
    rw [LinearMap.comp_apply, LinearMap.comp_apply, s.ρ_incl g h,
      lift_incl, lift_incl, hf]

@[simp] lemma inter_incl (x : s.V i) : s.inter f hf (s.incl i x) = f i x := rfl
end

/-- Action compatible with all frame-changing pullbacks. -/
structure Extra (B : Type*) [Group B] where
  r : ∀ i, Representation ℂ B (s.V i)
  comm {i j : I} {g} (h : Dom (lvl i) (lvl j) g) (b : B) (x : s.V i) :
    r j b (s.act h x) = s.act h (r i b x)

variable {B : Type*} [Group B] (a : s.Extra B)

def Extra.pull {s : MovSys I} (a : s.Extra B) {B' : Type*} [Group B']
    (f : B' →* B) : s.Extra B' where
  r i := (a.r i).comp f
  comm h b := a.comm h (f b)

def extraMap (b : B) : Module.End ℂ s.Col :=
  s.lift (fun i => s.incl i ∘ₗ a.r i b)
    (fun h x => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, push, a.comm]
      exact s.incl_push h _)

lemma extraMap_incl (b : B) (x : s.V i) :
    s.extraMap a b (s.incl i x) = s.incl i (a.r i b x) := rfl

def extraRep : Representation ℂ B s.Col where
  toFun := s.extraMap a
  map_one' := s.hom_ext fun _ _ => by simp [extraMap_incl]
  map_mul' _ _ := s.hom_ext fun _ _ => by simp [extraMap_incl]

lemma extra_incl (b : B) (x : s.V i) :
    s.extraRep a b (s.incl i x) = s.incl i (a.r i b x) := rfl

lemma commute_extra (g : G) (b : B) : Commute (s.colim.ρ g) (s.extraRep a b) := by
  apply s.hom_ext
  intro i x
  obtain ⟨j, h⟩ := (eventual i g).exists
  rw [Module.End.mul_apply, Module.End.mul_apply, extra_incl,
    s.ρ_incl g h, s.ρ_incl g h, extra_incl, a.comm]

def extendedRep : Representation ℂ (G × B) s.Col :=
  MonoidHom.noncommCoprod _ _ (s.commute_extra a)

/-- Colimit representation with the extra action. -/
abbrev extended : Rep ℂ (G × B) := .of (s.extendedRep a)

lemma extended_apply (g : G) (b : B) (x : s.Col) :
    (s.extended a).ρ (g, b) x = s.colim.ρ g (s.extraRep a b x) := rfl

lemma extended_one_right (g : G) : (s.extended a).ρ (g, 1) = s.colim.ρ g := by
  ext x; rw [extended_apply, map_one, Module.End.one_apply]

lemma extended_one_left (b : B) : (s.extended a).ρ ((1 : G), b) = s.extraRep a b := by
  ext x; rw [extended_apply, map_one, Module.End.one_apply]

lemma extended_incl (g : G) (b : B)
    (h : Dom (lvl i) (lvl j) (embed I g)) (x : s.V i) :
    (s.extended a).ρ (g, b) (s.incl i x) = s.incl j (s.act h (a.r i b x)) := by
  rw [extended_apply, extra_incl, s.ρ_incl g h]

/-- To check equivariance on the colimit, enough to check on all
transition maps for the given group element. -/
lemma comm_extended {M : Type*} [AddCommGroup M] [Module ℂ M] (f : s.Col →ₗ[ℂ] M)
    (g : G) (b : B) (u : Module.End ℂ M)
    (hf : ∀ {i j : I} (h : Dom (lvl i) (lvl j) (embed I g)) (x : s.V i),
      f (s.incl j (s.act h (a.r i b x))) = u (f (s.incl i x))) :
    f ∘ₗ (s.extended a).ρ (g, b) = u ∘ₗ f := by
  apply s.hom_ext
  intro i x
  obtain ⟨j, h⟩ := (eventual i g).exists
  rw [LinearMap.comp_apply, s.extended_incl a g b h]
  exact hf h x

end MovSys

@[simp] lemma LvlGroup.embed_lvl (g : GLAd) : embed Lvl g = g := rfl
@[simp] lemma LvlIndex.lvl_lvl (m : Lvl) : lvl m = m := rfl

end OAI.NumberTheory.Transcendence.Modularity.LLC
