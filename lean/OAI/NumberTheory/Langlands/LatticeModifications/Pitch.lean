module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Terminal
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Speeds
import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Order

/-!
# Fine and coarse contact depths guaranteed by the box reading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup FieldSetup.Scope
set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}
  {r : Station I l y} {A : Badges} {i : I}

lemma FieldSetup.QuakeShape.Accepts.startPanel {a : S.QuakeShape} {w s}
    (h : a.Accepts w s) (i j) (hij : a.Adjacent i j) :
    w (.inl (if s = true then j else i)) = s := by
  have hf : Exchange.Flip (a.arr false) (a.arr true) i j := hij
  rcases h with ⟨b,h,rfl⟩|⟨i',j',h',hi,hj,_⟩
  · exact h.resolve_right hf.no_plain
  · obtain ⟨rfl,rfl⟩ := hf.unique h'
    cases s <;> assumption

namespace FieldSetup.Scope.Quake

/-- Native contacts, specified on post depths. -/
def Tunes (q : l.Quake) (s : Bool) (x y : q.String s) (v : S.clock.Panel → ℝ) :=
  ∃ d, Tags.String.Box (Tags.depth p (Grain p)) d x y ∧ 0 < d (.inl 0) ∧
    ∀ j, d ((q.profile s).outIdx j) = v ((q.arr s).panelEquiv j)

end FieldSetup.Scope.Quake

namespace Station

def range (r : Station I l y) (b : Badge) : S.clock.Panel → ℝ :=
  S.clock.speed (r.s0.color b.col)

def sprint (r : Station I l y) (b : Badge) (i : I) : ℝ :=
  (r.x b).speed (r.micro i b)

lemma range_pos (r : Station I l y) (b j) : 0 < r.range b j :=
  S.clock.speed_pos _ _

lemma sprint_pos (r : Station I l y) (b i) : 0 < r.sprint b i := by
  unfold sprint; positivity

def reach (r : Station I l y) (b : Badge) (i : I) (R u : ℝ) : ℝ :=
  u * (R * r.sprint b i)

lemma small_note (r : Station I l y) (b : Badge) :
    ∃ a > 0, ∀ j, a ≤ r.range b j := by
  have h : ∀ᶠ a in nhds 0, ∀ j, a ≤ r.range b j :=
    Filter.eventually_all.mpr fun j => ge_mem_nhds (r.range_pos _ j)
  exact (eventually_mem_nhdsWithin.and
    (h.filter_mono (nhdsWithin_le_nhds (s := Set.Ioi 0)))).exists


/-- The string contacts we need, independently of the box realizing them. -/
structure Chime (r : Station I l y) (i : I) {A : Badges} (b : Badge) (R a u : ℝ)
    (X Y : r.poses A i) : Prop where
  label : X.label = Y.label
  offset : X.offset = Y.offset
  coarse (k : A.slots) (s) :
    ((r.v i).quake k).Tunes s ((X.pair k).string s) ((Y.pair k).string s)
      (fun _ => r.reach b i R u * a)
  fine (k : A.slots) :
    ((r.v i).quake k).Tunes (r.s0.side b.col)
      ((X.pair k).string _) ((Y.pair k).string _)
      (fun j => r.reach b i R u * r.range b j)

variable {b : Badge} {k : ℕ}

lemma Valid.chime {A' : Badges}
    (hv : r.Valid U A) (hb : b ∈ A.atSlot k) (hslot : A'.slots = {k})
    (ht : ((r.v i).quake k).Toll (r.v0.quake k).toll)
    (ahead : ((r.v i).quake k).Ahead)
    {a R u} (ha : 0 < a) (ha' : ∀ j, a ≤ r.range b j)
    (hR : 0 < R) (hu : 0 < u)
    {w} {L : ((r.v i).quake k).Loupe w} {z}
    (hw : (y k).Accepts w (r.s0.side b.col)) (hz : (y k).Clear w p (r.v0.tariff k) z)
    {hk : k ∈ A'.slots} {X Y : r.poses A' i} (hl : X.label = Y.label)
    (ho : X.offset = Y.offset)
    (hx : X.pair ⟨_,hk⟩ ∈ L.shell (z + R • r.rush b i u))
    (hy : Y.pair ⟨_,hk⟩ ∈ L.shell (z + R • r.rush b i u)) :
    r.Chime i b R a u X Y := by
  let t := r.reach b i R u
  have ht' : 0 < t := mul_pos hu (mul_pos hR (r.sprint_pos _ _))
  have he : R • r.rush b i u = t • r.walk b := by
    unfold rush
    rw [smul_smul, mul_left_comm]; rfl
  rw [he] at hx hy
  have hz' (j) : t * r.range b j.1 + (r.v0.quake k).toll ≤ (z + t • r.walk b) j := by
    rw [add_comm]
    exact add_le_add
      ((le_mul_of_one_le_left ht.1 (by exact_mod_cast p.property.pos)).trans
        (hz.pos j).le) le_rfl
  have eq (k' : A'.slots) : k' = ⟨_,hk⟩ :=
    Subtype.ext (Finset.mem_singleton.mp (hslot ▸ k'.property))
  refine ⟨hl,ho,?_,?_⟩
  · intro k' s
    rw [eq k']
    have ha0 := mul_pos ht' ha
    have hz0 := hz.add_dir (ClockData.smul_dropCone (hv.walk hb hw) ht')
    have hle (j) := (add_le_add_left (mul_le_mul_of_nonneg_left (ha' _) ht'.le) _).trans (hz' j)
    exact ⟨_, (ahead.coarse ht hz0 hx s ha0 hle).symm.trans
      (ahead.coarse ht hz0 hy s ha0 hle), ha0, fun _ => rfl⟩
  · intro k'
    rw [eq k']
    let q := (r.v i).quake k
    let s := r.s0.side b.col
    let d := (q.arr s).boxSpeed p (r.range b)
    have hd' : Profile.Native (p:ℝ) d :=
      ((q.arr s).boxSpeed_fast p.property.pos (hv.native_speed hb)).toNative
    have hd : Profile.Native (p:ℝ) (t • d) :=
      ⟨fun j => mul_pos ht' (hd'.pos j),
        fun j => mul_le_mul_of_nonneg_left (hd'.leg j) ht'.le, by
          rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
            mul_left_comm (p:ℝ)]
          exact mul_le_mul_of_nonneg_left hd'.cut ht'.le⟩
    have hdout (j) :
        (t • d) ((q.profile s).outIdx j) = t * r.range b ((q.arr s).panelEquiv j) :=
      congrArg (t * ·) ((q.arr s).boxSpeed_out ..)
    have hle (j) : q.outDepth s (t • d) j + (r.v0.quake k).toll ≤ (z + t • r.walk b) j := by
      rw [Quake.outDepth,hdout,Equiv.apply_symm_apply]
      exact hz' j
    exact ⟨_, (ahead.terminal ht hx s hw.startPanel hd hle).symm.trans
      (ahead.terminal ht hy s hw.startPanel hd hle), hd.pos _, hdout⟩

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
