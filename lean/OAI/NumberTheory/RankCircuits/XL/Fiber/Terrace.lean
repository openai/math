module
public import OAI.NumberTheory.RankCircuits.XL.Analytic.FiberAPI
public import OAI.NumberTheory.RankCircuits.XL.North.Surplus
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Spools
public import OAI.NumberTheory.RankCircuits.XL.Silk.Cuts
public import OAI.NumberTheory.RankCircuits.XL.Silk.Fg

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Analytic North Silk
open North.Over
open Nat (Primes)
open Analytic.FieldChart (stopDelta stopDelta_eq)

variable {q : Primes}

scoped instance (q) : Mist.Ultra (v q) := ⟨v_nonarch q⟩

lemma reduces (q) : Reduces (v q) q :=
  ⟨v_nonarch q, v_p_lt_one q⟩

/-- A uniform setting for finite extensions. Requiring stability under
inertia is convenient. -/
structure Terrace (q : Primes) where
  K : Subfield ℂ
  small : ∃ s : Set ℂ, s.Finite ∧ K = snow q ⊔ Subfield.closure s
  inert {τ} : τ ∈ inertia q → ∀ c ∈ K, rise q τ c ∈ K

namespace Terrace

instance : Preorder (Terrace q) := Preorder.lift K

lemma snow_le (A : Terrace q) : snow q ≤ A.K := by
  obtain ⟨_,_,e⟩ := A.small
  rw [e]; exact le_sup_left

lemma mono {A B : Terrace q} (h : A ≤ B) : A.K ≤ B.K := h

lemma complete (A : Terrace q) : Complete q A.K := by
  obtain ⟨s,hs,e⟩ := A.small
  rw [e]
  exact complete_adjoin _ hs

lemma uniformizer (A : Terrace q) : ∃ z, Uniformizer q A.K z := by
  obtain ⟨s,hs,e⟩ := A.small
  rw [e]
  exact exists_uniformizer_adjoin _ hs

lemma inert_adjoin {s : Set ℂ} (τ)
    (h : ∀ c ∈ s, rise q τ c ∈ snow q ⊔ Subfield.closure s) :
    ∀ c ∈ snow q ⊔ Subfield.closure s, rise q τ c ∈ snow q ⊔ Subfield.closure s := by
  have : snow q ⊔ Subfield.closure s ≤
      (snow q ⊔ Subfield.closure s).comap (rise q τ).toRingEquiv.toRingHom :=
    sup_le (fun _ hc => show rise q τ _ ∈ _ from
      (show snow q ≤ snow q ⊔ Subfield.closure s from le_sup_left)
        (rise_mem_snow _ τ hc))
      (Subfield.closure_le.mpr fun c hc => h c hc)
  exact fun _ h => this h

lemma cofinal {s : Set ℂ} (hs : s.Finite) (q) :
    ∃ A : Terrace q, Subfield.closure s ≤ A.K := by
  let t := ⋃ c ∈ s, Set.range fun τ : inertia q => rise q τ c
  let K := snow q ⊔ Subfield.closure t
  have tk : t ⊆ K := Subfield.closure_le.mp le_sup_right
  have ht : t.Finite := hs.biUnion fun c _ => finite_rise q c
  refine ⟨⟨K,⟨t,ht,rfl⟩,?_⟩,?_⟩
  · intro τ hτ
    apply inert_adjoin
    intro z hz
    obtain ⟨c,hc,σ,rfl⟩ := Set.mem_iUnion₂.mp hz
    exact tk (Set.mem_iUnion₂.mpr ⟨c,hc,⟨_,(inertia q).mul_mem hτ σ.2⟩,by
      dsimp; rw [map_mul]; rfl⟩)
  exact Subfield.closure_le.mpr fun c hc => tk (Set.mem_iUnion₂.mpr ⟨c,hc,1,by simp⟩)

lemma cover (q) (c) : ∃ A : Terrace q, c ∈ A.K := by
  obtain ⟨A,h⟩ := cofinal (Set.finite_singleton c) q
  exact ⟨A,Subfield.closure_le.mp h rfl⟩

instance : IsDirectedOrder (Terrace q) where
  directed A B := by
    obtain ⟨s,hs,es⟩ := A.small
    obtain ⟨t,ht,et⟩ := B.small
    obtain ⟨C,h⟩ := cofinal (hs.union ht) q
    rw [Subfield.closure_union, sup_le_iff] at h
    exact ⟨C,show A.K ≤ C.K from es ▸ sup_le C.snow_le h.1,
      show B.K ≤ C.K from et ▸ sup_le C.snow_le h.2⟩

end Terrace

/-- Canonical vertical. -/
def glow (q) := stopDelta <| gaussV (v q)

lemma glow_eq (q) : glow q = gaussV (v q) := stopDelta_eq _

lemma glow_na [FiberAPI] (q) : IsNonarchimedean (glow q) :=
  (glow_eq q).symm ▸ Passive.gauss_nonarch (v_nonarch q)

scoped instance [FiberAPI] (q) : Mist.Ultra (glow q) := ⟨glow_na q⟩

lemma glow_const [FiberAPI] (q) (c : ℂ) : glow q (constX c) = v q c :=
  (glow_eq q).symm ▸ Passive.gauss_const (v_nonarch q) c

section Disk

/-- A discrete cut. -/
structure Tick (w : AbsoluteValue X ℝ) (F R : Span X) (z : X) : Prop where
  safe : Safe F
  mem {x} : x ∈ R ↔ x ∈ F ∧ w x ≤ 1
  zf : z ∈ F
  nz : z ≠ 0
  small : w z < 1
  bound {x} : x ∈ F → w x < 1 → w x ≤ w z

namespace Tick

variable {w : AbsoluteValue X ℝ} {F R : Span X} {z x y : X}
variable (t : Tick w F R z)
include t

lemma rz : z ∈ R := t.mem.mpr ⟨t.zf,t.small.le⟩

lemma le : R ≤ F := fun _ h => (t.mem.mp h).1

lemma val (h : x ∈ R) : w x ≤ 1 := (t.mem.mp h).2

lemma box : Box R :=
  ⟨Span.one_le.mpr (t.mem.mpr ⟨t.safe.box.one_mem, by mist only⟩),
    Span.mul_le.mpr fun _ _ a b =>
      t.mem.mpr ⟨t.safe.box.mul_mem (t.le a) (t.le b),by mist only [t.val a,t.val b]⟩⟩

lemma unit : UnitAt R x ↔ x ∈ F ∧ w x = 1 :=
  ⟨fun h => ⟨t.le h.mem, by mist only [h.ne,t.val h.mem,t.val h.inv_mem]⟩,
   fun ⟨a,b⟩ => ⟨by mist only [b], t.mem.mpr ⟨a,b.le⟩,
     t.mem.mpr ⟨t.safe.inv a,by mist only [b]⟩⟩⟩

lemma scale (hy : y ∈ F) : x ∈ R * ⌜y⌝ ↔ x ∈ F ∧ w x ≤ w y := by
  constructor
  · intro h
    obtain ⟨a,ha,rfl⟩ := mem_mul_atom.mp h
    exact ⟨t.safe.box.mul_mem (t.le ha) hy, by mist only [t.val ha]⟩
  rintro ⟨hx,h⟩
  by_cases n : x = 0
  · silk
  have ny : y ≠ 0 := by mist only [h,n]
  have : x / y ∈ R := t.mem.mpr ⟨by silk [t.safe],by mist only [h,ny]⟩
  silk

lemma vanishes : x ∈ R * ⌜z⌝ ↔ x ∈ F ∧ w x < 1 :=
  (t.scale t.zf).trans ⟨fun ⟨a,b⟩ => ⟨a,b.trans_lt t.small⟩,
    fun ⟨a,b⟩ => ⟨a,t.bound a b⟩⟩

lemma ring : Local R (R * ⌜z⌝) where
  box := t.box
  pocket := by silk [t.rz,t.box]
  proper := by simp [Span.one_le,t.vanishes]
  inv x hx h := by
    rw [t.vanishes, and_iff_right (t.le hx)] at h
    exact (t.unit.mpr ⟨t.le hx, (t.val hx).antisymm (not_lt.mp h)⟩).inv_mem

lemma power (n : ℕ) : x ∈ R * ⌜z ^ n⌝ ↔ x ∈ F ∧ w x ≤ w z ^ n := by
  rw [t.scale (t.safe.box.pow_mem t.zf n), map_pow]

lemma root : RootClosed F R :=
  fun _ h _ p a => t.mem.mpr ⟨h, by mist only [p,t.val a]⟩

lemma separated (h : ∀ n : ℕ, x ∈ R * ⌜z ^ n⌝) : x = 0 := by
  by_contra nx
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (w.pos nx) t.small
  exact hn.not_ge ((t.power n).mp (h n)).2

/-- One-digit improvement. -/
lemma digit (h : x ∈ F) {n : ℕ} (s : w x < w z ^ n) :
    w x ≤ w z ^ (n+1) := by
  have := t.bound (show x / z ^ n ∈ F by silk [t.safe,t.zf]) (by mist only [s])
  rw [pow_succ]
  mist only [t.nz,this]

lemma noeth : Noeth R R where
  «over» := t.box.over
  small I ov le := by
    classical
    by_cases h : ∀ n : ℕ, I ≤ R * ⌜z ^ n⌝
    · have : I = 0 := le_antisymm (fun _ hi =>
        (t.separated (fun n => h n hi)) ▸ zero_mem _) bot_le
      rw [this]; exact FG.zero _
    push Not at h
    have k := Nat.find_spec h
    generalize e : Nat.find h = n at k
    cases n with
    | zero => simp [le] at k
    | succ n =>
      have prev : I ≤ R * ⌜z ^ n⌝ := not_not.mp (Nat.find_min h (show n < _ by omega))
      obtain ⟨x,hx,nx⟩ : ∃ x ∈ I, x ∉ R * ⌜z ^ (n+1)⌝ := by
        by_contra! g; exact k (fun y => g y)
      obtain ⟨y,hy,rfl⟩ := mem_mul_atom.mp (prev hx)
      have : I = R * ⌜z ^ n⌝ := by silk [t.ring,y⁻¹]
      rw [this]
      exact FG.atom ..

end Tick
end Disk

namespace Terrace

variable (A : Terrace q)

/-- Constant field inside X. -/
def C : Span X := stopDelta <| subfield (A.K.map constX)

/-- Its integers. -/
def O : Span X := stopDelta (A.C ⊓ disk (glow q))

def π : ℂ := stopDelta A.uniformizer.choose

lemma uniform : Uniformizer q A.K A.π := by
  rw [π,stopDelta_eq]
  exact A.uniformizer.choose_spec

def z : X := constX A.π

lemma z_eq : A.z = constX A.π := rfl

lemma mem_C {x} : x ∈ A.C ↔ ∃ c ∈ A.K, constX c = x := by
  rw [C,stopDelta_eq,mem_subfield]; rfl

lemma safeC : Safe A.C := by
  rw [C,stopDelta_eq]; exact safe_subfield _

lemma zc : A.z ∈ A.C := A.mem_C.mpr ⟨_,A.uniform.1,rfl⟩

lemma nz : A.z ≠ 0 := (map_ne_zero _).mpr A.uniform.2.1

variable [FiberAPI]

lemma small_z : glow q A.z < 1 := by
  rw [z,glow_const]; exact A.uniform.2.2.1

lemma integers : Tick (glow q) A.C A.O A.z where
  safe := A.safeC
  mem {_} := by rw [O,stopDelta_eq,Span.mem_inf,mem_disk (glow_na _)]
  zf := A.zc
  nz := A.nz
  small := A.small_z
  bound := by
    intro x hx
    obtain ⟨c,hc,rfl⟩ := A.mem_C.mp hx
    rw [z,glow_const,glow_const]
    exact A.uniform.2.2.2 _ hc

lemma boxO : Box A.O := A.integers.box

lemma integral {c} (hc : c ∈ A.K) (s : v q c ≤ 1) : constX c ∈ A.O :=
  A.integers.mem.mpr ⟨A.mem_C.mpr ⟨_,hc,rfl⟩, by rwa [glow_const]⟩

lemma snowO {c} (hc : c ∈ snow q) (s : v q c ≤ 1) : constX c ∈ A.O :=
  A.integral (A.snow_le hc) s

lemma thick : Thick A.z A.O := by
  intro u hu step
  have p : Spools A.z A.O u := ⟨hu,step⟩
  choose c hc e using fun i => A.mem_C.mp (A.integers.le
    (p.mem (by silk [A.boxO,A.integers.rz]) i))
  obtain ⟨x,hx,h⟩ := A.complete _ ((glow q).pos A.nz) A.small_z c
    (fun i => ⟨hc i,by rw [← glow_const,map_sub,e,e]; exact ((A.integers.power _).mp (step i)).2⟩)
  have s (i) : constX x - u i ∈ A.O * ⌜A.z ^ i⌝ := by
    rw [A.integers.power,← e,← map_sub,glow_const]
    exact ⟨A.mem_C.mpr ⟨_,sub_mem hx (hc _),rfl⟩,h _⟩
  exact ⟨_,by silk [s 0],s⟩

end Terrace
end OAI.NumberTheory.RankCircuits.XL.Fiber
