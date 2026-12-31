module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Pilot

/-!
# Uniform tiers and echoes on a raft
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p)

open scoped AtSea

local notation "Sea" => l.field.osc

abbrev PoleCoset (S : FieldSetup F) (p : Nat.Primes) :=
  Coset S.n S.Emb (WI p) (WR p)

abbrev home : PoleCoset S p := Palm.leaves l.field a.port

def Lee (e : S.Emb) : Prop :=
  ∀ r, l.above (a.shape.step r).factor ≠ l.above e

lemma lee_keel {e} (w : a.Lee e) (k : l.Tack) :
    a.port e = a.keel k e := by
  rw [port, a.spot_lee _ _ w, keel]; split
  · rename_i q
    exact (a.spot_lee _ _ (fun r h => w r (h.trans q))).symm
  · rfl

/-- Terminal reduction has known spirit. -/
structure Buoy (n : ℕ) (Y : PoleCoset S p) : Prop where
  bound : Y.Bounded n
  degree : Y.red.degreeAt = a.home.red.degreeAt
  lee (e) : a.Lee e → Y.red.portion e = a.home.red.portion e

variable {z}

abbrev Moored (n) (x : a.String z) := a.Buoy n (x.lat (Fin.last _))

structure Hull (n : ℕ) : Prop where
  base : a.home.Bounded n
  dock {k} {Q : Osc l.field} {x b} :
    Palm.Grip Q (a.keel k) a.port x → 0 ≤ b → x.Clean b →
      Dock.Ready (Coset.mk Q.WB x) b n
  shore {k} {x} {Y : PoleCoset S p} :
    Palm.Grip Sea (a.keel k) a.port x → Y.toMer = Coset.mk _ x →
      a.Buoy n Y

lemma hull [MatchAPI] : ∃ n₀, ∀ n ≥ n₀, a.Hull n := by
  obtain ⟨m, b⟩ := a.home.exists_bounded
  choose d hd using fun k => Palm.dock l.field (a.keel k) a.port
  choose s hs using fun k => Palm.shore l.field (a.keel k) a.port
  obtain ⟨r, big⟩ := (Set.finite_range (fun k => max (d k) (s k).toNat)).bddAbove
  have cut (k) : max (d k) (s k).toNat ≤ r := big ⟨k, rfl⟩
  refine ⟨max r m.toNat, fun n le => ⟨b.weaken (by omega), ?_, ?_⟩⟩
  · intro k Q x b g p c
    obtain ⟨u, i, j, l⟩ := hd k g p c
    exact ⟨u, i, j, l.trans (by have := cut k; omega)⟩
  · intro k x Y g e
    obtain ⟨bound, deg, f⟩ := hs k g e
    exact ⟨bound.weaken (by have := cut k; omega), deg, fun e w => f e (a.lee_keel w _)⟩

lemma root_red (z) :
    ((a.root z).lat (Fin.last _)).red = a.home.red := by
  obtain ⟨s, p, h⟩ := TagSynch.residual z
  rw [a.root_lat]
  apply Coset.Close.red _ p
  rw [Coset.close_portions]
  intro e
  rw [home, Palm.leaves, feather_z, Palm.nest, Coset.portion_mk, Coset.portion_mk]
  refine Coset.close_mk.mpr ⟨1, ?_⟩
  rw [map_one, mul_one]; exact a.beam_congr z h ⟨e, false⟩ _

lemma moored {n} (d : a.Hull n) {x : a.String z}
    (h : (x.lat (Fin.last _)).red = ((a.root z).lat (Fin.last _)).red) : a.Moored n x := by
  rw [root_red] at h
  exact ⟨by rw [Coset.Bounded, h]; exact d.base, by rw [h], by rw [h]; simp⟩

/-- Echo is maintained on edits at the tame points; also useful at
all other points during pricing. -/
def Echo (k : l.Tack) (g : Gauge S.n Unit (Sea).WB) (G : Rows l (Sea).WB)
    (u : a.Jibs (Sea).WB) (s : ℝ) (x : a.String z) : Prop :=
  ∃ J, a.Spin z Sea G J ∧ a.Near Sea k g J s ∧ a.Pairs J u x

namespace Echo

variable {a} {k : l.Tack} {g : Gauge S.n Unit l.field.osc.WB} {G : Rows l l.field.osc.WB}
  {u : a.Jibs l.field.osc.WB} {s : ℝ} {x y : a.String z}

lemma unique (h : a.Echo k g G u s x) (h' : a.Echo k g G u s y) (hs : 0 < s) :
    x = y := by
  obtain ⟨J, f, n, p⟩ := h
  obtain ⟨J', f', n', p'⟩ := h'
  cases f.rigid f' hs (fun r => (n r).symm.trans (n' r))
  exact p.unique p'

lemma moored (h : a.Echo k g G u s x) {n} (d : a.Hull n) {L}
    (cape : Cape Sea g L) (hs : 0 < s)
    (clear : Clear z (s+2*(k.fieldSize * L))) : a.Moored n x := by
  obtain ⟨_, _, near, p⟩ := h
  exact d.shore (cape.mastEnd _ _ hs clear near) p.stern

end Echo
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
