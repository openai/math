module

public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Cradle
public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting

/-!
# Concrete roots for anchors

In low-then-high balanced order both choices of cradles can be used.
`front = true`: low block dominant; `false`: high block dominant,
with displacement chosen so rotating that block to the front recovers
zero displacement. Here are constructions and a verification that the
reference node is rational (explicit diagonal powers on residual lattice
chain, endpoint exponents invariant under Frobenius permutation).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor FieldSetup Scope Tori

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : S.QuakeShape}

structure Alignment (l : S.Scope p) (a : S.QuakeShape) where
  low : S.Leg → Bool
  m : S.Emb → ℕ
  ord : a.Ordinary
  grouped : (a.arr false).Grouped low
  blocks : (a.arr false).Blocks low m
  pos : ∀ e, 0 < m e
  inv : ∀ e, m (l.perm e) = m e

namespace Alignment
variable (h : Alignment l a)

lemma arranged (z) : (⟨a,z⟩ : l.Quake).Arranged false h.low h.m :=
  ⟨h.grouped,h.blocks,h.pos,h.inv⟩

include h in
lemma fits {f} {t : Terrain l (fun _ => a)} (legal : Terrain.Legal f t) :
    Terrain.Fits f t where
  legal := legal
  openQ _ _ := Or.inl h.ord
  dividedQ _ _ := Or.inl h.ord

def active : Bool → S.Leg → Bool
  | true => h.low
  | false => fun i => !(h.low i)

abbrev mu := Step.blockMu S.n h.m

def disp : Bool → Cochar S.n S.Emb
  | true => 0
  | false => -h.mu

variable (front : Bool)

lemma part (d) : (a.arr false).part (h.active false) d =
    (a.arr false).part h.low !d := by
  unfold Arrangement.part
  congr 1
  funext i
  cases d <;> simp [active]

lemma balanced : (a.arr false).Blocks (h.active front) h.m := by
  cases front
  · intro d
    rw [part]
    exact h.blocks _
  · exact h.blocks

lemma mu_invariant : shift l.perm h.mu = h.mu := Step.shift_blockMu _ _ _ h.inv

lemma disp_invariant : shift l.perm (h.disp front) = h.disp front := by
  cases front <;> simp [disp,h.mu_invariant]

abbrev nest : l.Nest := ⟨a,h.active front,h.disp front⟩

def cradle : Cradle l a :=
  Cradle.of (h.nest front) (Nest.ready _ (by
    change GoodD _ ((a.arr false).eta _) _
    rw [GoodD, (h.balanced front).sum_eta, add_zero]
    exact h.disp_invariant front))

abbrev exponent (j : (a.arr false).profile.Vertex) :=
  color ((a.arr false).eta (h.active front)) (h.disp front) (passed (a.arr false) j)

attribute [local instance] diagLaw

lemma path (j : (a.arr false).profile.Vertex) :
    (h.cradle front).ref.lat j = Coset.mk _ (dg (powv pu (h.exponent front j))) := by
  let q : l.Quake := ⟨a, Cradle.residual S p⟩
  have eq : q.z = fun _ => pu := by
    funext i; apply Units.ext
    rw [pu_val]
    exact map_natCast _ _
  change Coset.mk _ (dg (column l.perm ((a.arr false).eta (h.active front))
    q.z (h.disp front) (passed (a.arr false) j))) = _
  rw [eq, column_pu]
  · exact (h.cradle front).ready.degree

def mid : (a.arr false).profile.Vertex :=
  ⟨((a.arr false).part h.low true).length, by
    change _ < (a.arr false).word.length + 1
    simp only [Arrangement.word, List.length_map]
    apply Nat.lt_succ_of_le
    exact List.length_filter_le ..⟩

lemma mem_passed_mid (i : S.Leg) :
    i ∈ passed (a.arr false) h.mid ↔ h.low i = true := by
  rw [mem_passed_iff, h.grouped]
  simp [mid, Arrangement.mem_part]

lemma exp_start : h.exponent front 0 = - h.disp front := by
  simp [exponent,color,(h.balanced front).sum_eta]

lemma exp_end : h.exponent front (Fin.last _) = - h.disp front := by
  simp [exponent,color]

set_option backward.isDefEq.respectTransparency.types false in
lemma exp_mid :
    h.exponent front h.mid = if front then h.mu else 0 := by
  let : DecidableEq S.Leg := fun _ _ => Classical.propDecidable _
  let s := passed (a.arr false) h.mid
  cases front
  · have v : (∑ i ∈ sᶜ, (a.arr false).eta (h.active false) i) = h.mu := by
      convert (h.balanced false).active_sum using 2
      ext i
      simp [s,h.mem_passed_mid,active]
    change -(-h.mu) - _ = 0
    exact sub_eq_zero.mpr ((neg_neg _).trans v.symm)
  · have v : (∑ i ∈ s, (a.arr false).eta (h.active true) i) = h.mu := by
      convert (h.balanced true).active_sum using 2
      ext i
      simp [s,h.mem_passed_mid,active]
    change -0 - _ = h.mu
    rw [sub_eq_iff_eq_add, neg_zero, ← v]
    exact ((Finset.sum_add_sum_compl ..).trans (h.balanced true).sum_eta).symm

private abbrev rig : l.Rig := ⟨a,false,h.low,h.m,h.arranged⟩

private lemma turned_zero (z : S.Timbre p) : turned 0 z = z := by
  funext i
  cases i <;> simp [turned,Tag.F_zero]

private lemma front_spin :
    ∃ g : (h.nest true).Spinner, g.rig = h.rig ∧ g.k = 0 := by
  have ready := (h.cradle true).ready
  have more (z : S.Timbre p) :
      ∃ e : ((h.nest true).cue z).String false ≃ h.rig.String (turned 0 z),
      Quake.Spin 0 e ∧
        ∀ B d, e (((h.nest true).pose ready z B d).string false) = h.rig.cm B (turned 0 z) := by
    rw [turned_zero]
    exact ⟨_,Quake.Spin.nil _ _,fun _ _ => rfl⟩
  choose e spin cm using more
  exact ⟨⟨ready,h.rig,0,0,e,spin,cm⟩,rfl,rfl⟩

lemma front_spun : (h.nest true).Spun := ⟨h.front_spin.choose⟩

lemma front_shines {z β} (lit : ((h.nest true).cue z).Lit h.low β) :
    (h.nest true).Shines z := by
  obtain ⟨g,r,k⟩ := h.front_spin
  refine ⟨g, β, ?_⟩
  rw [r,k,turned_zero]
  exact lit

end Alignment
end OAI.NumberTheory.Langlands.LatticeModifications.Stack
