module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Nest
public import OAI.NumberTheory.RankCircuits.XL.Seed.Paint

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North Filter Topology

/-- A finite character of Galois over K, presented at all embeddings. -/
structure Hum (K : Type) [Field K] where
  val : Emb K → GQ → Phase
  mul {a : Emb K} {g h : GQ} (hg : g ∈ a.den) (hh : h ∈ a.den) :
    val a (g*h) = val a g + val a h
  move {a : Emb K} (h : GQ) {g} (hg : g ∈ (h • a).den) :
    val (h • a) g = val a (h⁻¹*g*h)
  quiet (a : Emb K) : ∀ᶠ g in 𝓝 1, g ∈ a.den → val a g = 0

namespace Hum
variable {K : Type} [Field K] (χ η : Hum K)

lemma one (a) : χ.val a 1 = 0 := (χ.quiet a).self_of_nhds (one_mem _)

lemma inv {a : Emb K} {g} (hg : g ∈ a.den) : χ.val a g⁻¹ = -χ.val a g :=
  eq_neg_of_add_eq_zero_left (by rw [← χ.mul (a.den.inv_mem hg) hg, inv_mul_cancel,χ.one])

instance : Sub (Hum K) where
  sub χ η := {
    val a g := χ.val a g - η.val a g
    mul hg hh := by rw [χ.mul hg hh,η.mul hg hh]; abel
    move h _ hg := by rw [χ.move h hg,η.move h hg]
    quiet a := ((χ.quiet a).and (η.quiet a)).mono fun _ m hg ↦ by rw [m.1 hg,m.2 hg,sub_self]
  }

lemma sub_val (a g) : (χ-η).val a g = χ.val a g - η.val a g := rfl

def hush (a : Emb K) : Subgroup GQ where
  carrier := {g | g ∈ a.den ∧ χ.val a g = 0}
  one_mem' := ⟨one_mem _, χ.one _⟩
  mul_mem' hg hh := ⟨a.den.mul_mem hg.1 hh.1, (χ.mul hg.1 hh.1).trans (by rw [hg.2,hh.2,zero_add])⟩
  inv_mem' hg := ⟨a.den.inv_mem hg.1, (χ.inv hg.1).trans (by rw [hg.2,neg_zero])⟩

lemma hush_smul (a : Emb K) (h g : GQ) :
    g ∈ χ.hush (h • a) ↔ h⁻¹*g*h ∈ χ.hush a := by
  change (_ ∧ _) ↔ (_ ∧ _)
  rw [← Emb.den_smul]
  exact and_congr_right fun e ↦ by rw [χ.move h e]

def Pure (p : Nat.Primes) :=
  ∀ g ∈ inertia p, ∀ a : Emb K, loc p g ∈ χ.hush a

def On (S : Finset Nat.Primes) := ∀ p ∉ S, χ.Pure p

lemma Pure.glass {χ : Hum K} {p} (h : χ.Pure p) : Glassy K p :=
  fun g hg a ↦ (h g hg a).1

lemma Pure.sub {χ η : Hum K} {p} (h : χ.Pure p) (k : η.Pure p) : (χ-η).Pure p :=
  fun g hg a ↦ ⟨(h g hg a).1, by rw [sub_val,(h g hg a).2,(k g hg a).2,sub_self]⟩

variable [NumberField K]

lemma hush_open (a : Emb K) : IsOpen (χ.hush a : Set GQ) :=
  Subgroup.isOpen_of_mem_nhds _ (((a.den_open.eventually_mem (one_mem _)).and
    (χ.quiet a)).mono fun _ e ↦ ⟨e.1,e.2 e.1⟩)

lemma usual : ∀ᶠ p in cofinite, χ.Pure p := by
  obtain ⟨a⟩ : Nonempty (Emb K) := inferInstance
  refine (eventual_inertia _ ((χ.hush_open a).mem_nhds (one_mem _))).mono
    (fun p hp g hg b ↦ ?_)
  obtain ⟨t,rfl⟩ := a.trans b
  exact (χ.hush_smul ..).mpr (hp g hg t)

def ping (v : V K) : Phase :=
  if Glassy K v.p then χ.val (send (v := v) rfl).choose (fr v.p ^ v.f) else 0

def tint : Tint K :=
  Finsupp.liftAddHom fun v ↦ {
    toFun := (· • χ.ping v)
    map_zero' := zero_smul ..
    map_add' _ _ := add_smul ..
  }

lemma atom (v : V K) : χ.tint v.atom = χ.ping v := by
  rw [tint,V.atom,Finsupp.liftAddHom_apply_single]
  exact one_smul ..

lemma sub_ping (v) : (χ-η).ping v = χ.ping v - η.ping v := by
  unfold ping; split
  · rfl
  · simp

lemma ping_eq {p} (g : Glassy K p) {v : V K} (a : Emb K) (e : post p a = v) :
    χ.ping v = χ.val a (fr p ^ v.f) := by
  obtain rfl : p = v.p := by rw [← e,post_p]
  let b := (send (v := v) rfl).choose
  have eb : post v.p b = v := (send (v := v) rfl).choose_spec
  obtain ⟨z,rfl⟩ := (g.fiber b a).mp (eb.trans e.symm)
  have fix : fr v.p ^ v.f ∈ (fr v.p ^ z • b).den := by
    change _ • _ = _
    simpa [e] using g.fixes (fr v.p ^ z • b)
  rw [ping,ite_eq_left g,χ.move _ fix,mul_assoc,((Commute.refl _).pow_left _).zpow_right z |>.eq,
    inv_mul_cancel_left]

lemma across (a b : Emb K) {g} (hg : g ∈ b.den) :
    ∃ t ∈ a.den, χ.val a t = χ.val b g := by
  obtain ⟨u,rfl⟩ := a.trans b
  exact ⟨_, (a.den_smul ..).mp hg, (χ.move u hg).symm⟩

def tones : AddSubgroup Phase where
  carrier := {x | ∀ a, ∃ t ∈ a.den, χ.val a t = x}
  zero_mem' a := ⟨_,one_mem _,χ.one a⟩
  add_mem' hx hy a :=
    let ⟨g,hg,e⟩ := hx a; let ⟨h,hh,f⟩ := hy a
    ⟨_,a.den.mul_mem hg hh,by rw [χ.mul hg hh,e,f]⟩
  neg_mem' hx a :=
    let ⟨g,hg,e⟩ := hx a; ⟨_,a.den.inv_mem hg,by rw [χ.inv hg,e]⟩

lemma tone {a : Emb K} {g} (hg : g ∈ a.den) : χ.val a g ∈ χ.tones :=
  fun b ↦ χ.across b a hg

omit [NumberField K] in
lemma hits (a) (x : χ.tones) : ∃ t ∈ a.den, χ.val a t = x.val :=
  x.prop a

lemma ping_tone : ∀ v, χ.ping v ∈ χ.tones :=
  every_post fun p a ↦ by
    by_cases g : Glassy K p
    · rw [χ.ping_eq g a rfl]; exact χ.tone (g.fixes _)
    · rw [ping,ite_eq_right (by simpa)]
      exact zero_mem _

def order := Nat.card χ.tones

lemma extend (a : Emb K) (v : GQ → Phase)
    (mul : ∀ g ∈ a.den, ∀ h ∈ a.den, v (g*h) = v g + v h)
    (quiet : ∀ᶠ g in 𝓝 1, g ∈ a.den → v g = 0) :
    ∃ χ : Hum K, ∀ g ∈ a.den, χ.val a g = v g := by
  choose f e using a.trans
  have mem {b g} (hg : g ∈ b.den) : (f b)⁻¹*g*f b ∈ a.den := (a.den_smul ..).mp (by rwa [e])
  let val (b : Emb K) (g) := v ((f b)⁻¹*g*f b)
  have at' (x : GQ) (g) (hg : g ∈ (x • a).den) : val (x • a) g = v (x⁻¹*g*x) := by
    let t := f (x • a)
    have mt : t⁻¹*x ∈ a.den := by
      change (f (x • a))⁻¹ * x ∈ a.den
      change _ • a = a
      rw [mul_smul,inv_smul_eq_iff,e]
    apply add_right_cancel (b := v (t⁻¹*x))
    rw [add_comm (v (x⁻¹*g*x)), ← mul _ mt _ ((a.den_smul ..).mp hg)]
    unfold val
    rw [← mul _ (mem hg) _ mt]
    congr 1; dsimp only [t]; group
  refine ⟨{
    val := val
    mul hg hh := by
      unfold val
      rw [← mul _ (mem hg) _ (mem hh)]
      congr 1; group
    move {b} y {g} hg := by
      obtain ⟨x,rfl⟩ := a.trans b
      rw [at' x _ ((Emb.den_smul ..).mp hg)]
      rw [← mul_smul] at hg ⊢
      rw [at' _ _ hg]
      rw [mul_inv_rev]; simp only [mul_assoc]
    quiet b := by
      have t : Tendsto (fun g ↦ (f b)⁻¹*g*f b) (𝓝 1) (𝓝 1) := by
        simpa using ((tendsto_const_nhds (x := (f b)⁻¹)).mul
          (tendsto_id (x := 𝓝 (1:GQ)))).mul (tendsto_const_nhds (x := f b))
      exact (t.eventually quiet).mono fun _ h m ↦ h (mem m)
  }, fun g hg ↦ ?_⟩
  simpa using at' 1 g (by simpa)

end Hum
end OAI.NumberTheory.RankCircuits.XL.Seed
