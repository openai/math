module

public import OAI.NumberTheory.Langlands.Search.Tile.Address
public import OAI.NumberTheory.Langlands.Search.Tile.Panel
public import OAI.NumberTheory.Langlands.Search.Tile.Tube.Reverse

/-!
# Kits

A kit fixes a zoom and, depending on cell history, marker stamps. With a rig
it selects those dots that get paths and the corresponding child tubes.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Search.Tile

structure Kit (g n k : ℕ) (a : Ax g) where
  zoom : Zoom g n a
  panel : Address g n → Panel g n k a

variable {g n k : ℕ} {a : Ax g}
variable {L : Type} [CompleteLattice L]

def Tube.reverse (p : Tube g n L) (w : World g n L)
    (z : Zoom g n a) (q : Dot g n a) : Tube g n L :=
  Fin.cases (motive := fun a => Zoom g n a → Dot g n a → Tube g n L)
    (fun _ _ => p) (fun _ ζ v => p.back w ζ v) a z q

namespace Kit

variable (K : Kit g n k a)

def sheet (b : Bin n) (x : Cell g n) := K.panel (address a b x)

/-- Cell belonging to a marker. -/
def Mark (d : Dock g n k) (b : Bin n) (x : Cell g n) : Prop :=
  Live a b x ∧ x a ∈ ((K.sheet b x).stamp d).squares

structure OK (c : ℝ) : Prop where
  zoom : K.zoom.OK c
  panel (A) : (K.panel A).OK K.zoom
  swath (s : Win g n) {x d} : K.Mark d s.1 x → Swath s x

variable (r : Rig g n k a)
variable {b b' : Bin n} {x x' : Cell g n}

lemma sheet_congr (h : Here a b b' x x') : K.sheet b x = K.sheet b' x' :=
  congrArg _ h.address_eq

lemma mark_congr (d) (h : a ≠ 0 → b = b') :
    K.Mark d b x ↔ K.Mark d b' x := by
  have he : Here a b b' x x := .same h
  rw [Mark, Mark, he.live, K.sheet_congr he]

variable (b x)

/-- Dot allowed. -/
structure Has (ℓ : Lab g n a) : Prop where
  mem : Live a b x → (ℓ,x a) ∈ ((K.sheet b x).program r).all
  win : ¬Live a b x → ℓ = r.win

lemma has_win : K.Has r b x r.win :=
  ⟨fun _ => (K.sheet b x).mk_all .., fun _ => rfl⟩

variable (w : World g n L) (p : Tube g n L)

open scoped Classical in
def child (ℓ : Lab g n a) : Tube g n L :=
  if Live a b x then
    p.forward w K.zoom (((K.sheet b x).program r).before b (ℓ,x a)) (ℓ,x a)
  else p.reverse w K.zoom (ℓ,x a)

variable {b x} {ℓ ℓ' : Lab g n a}

lemma child_live (hl : Live a b x) :
    K.child r b x w p ℓ =
      p.forward w K.zoom (((K.sheet b x).program r).before b (ℓ,x a)) (ℓ,x a) :=
  ite_eq_left hl

lemma child_exit (hl : ¬Live a b x) :
    K.child r b x w p ℓ = p.reverse w K.zoom (ℓ,x a) :=
  ite_eq_right hl


lemma child_congr (he : Agree (a.val + 1) x x') :
    K.child r b x w p ℓ = K.child r b x' w p ℓ := by
  have h : Here a b b x x' := ⟨fun _ => rfl, he.mono (Nat.le_succ _)⟩
  unfold child
  rw [K.sheet_congr h, he a (Nat.lt_succ_self _)]
  classical
  exact if_congr h.live rfl rfl

variable {K r w p} {c : ℝ} {d : Dock g n k}

namespace OK

lemma sheet (h : K.OK c) (b x) : (K.sheet b x).OK K.zoom :=
  h.panel _

lemma initial (h : K.OK c) (hm : K.Mark d b x) :
    Initial (x a).2 :=
  (h.sheet b x).initial hm.2

lemma dead (h : K.OK c) (hm : K.Mark d b x) :
    ¬Live (a.val + 1) b x :=
  fun hl => (hl a (Nat.lt_succ_self _)).1 (h.initial hm)

end OK

lemma has_test (hr : r.OK) (θ) (hm : K.Mark d b x) :
    K.Has r b x (r.test d θ) :=
  ⟨fun _ => Set.mem_iUnion.mpr ⟨d.1, ((K.sheet b x).program_ok hr).sub _
    ((K.sheet b x).test_mem r hm.2 θ)⟩, fun hl => (hl hm.1).elim⟩


namespace OK
variable [Ranked L] [CutOK L]
variable (h : K.OK w.c) (hp : p.OK w a) (hr : r.OK)
include h hp hr

lemma step (he : K.Has r b x ℓ) : p.Step w K.zoom (ℓ,x a) (K.child r b x w p ℓ) := by
  by_cases hl : Live a b x
  · rw [K.child_live _ _ _ hl]
    exact (h.sheet b x).step hp h.zoom hr (he.mem hl) b
  rw [K.child_exit _ _ _ hl]
  cases a using Fin.cases
  · exact (hl Live.zero).elim
  · exact hp.back_step h.zoom _

lemma apart (he : K.Has r b x ℓ) (he' : K.Has r b x' ℓ')
    (ha : Agree a.val x x') (hne : (ℓ,x a) ≠ (ℓ',x' a)) :
    (K.child r b x w p ℓ).Apart (K.child r b x' w p ℓ') := by
  have hg : Here a b b x x' := ⟨fun _ => rfl, ha⟩
  by_cases hl : Live a b x
  · have hl' := hg.live.mp hl
    rw [K.child_live _ _ _ hl, K.child_live _ _ _ hl', K.sheet_congr hg]
    have hq := he.mem hl
    rw [K.sheet_congr hg] at hq
    have hv := he'.mem hl'
    have hok := (K.sheet b x').program_ok hr
    rcases hok.ordered b hq hv hne with hs | hs
    · left
      rw [hp.forward_top h.zoom (hok.ready b hq), Tube.forward_bot]
      exact p.acc_mono w _ hs
    · right
      rw [hp.forward_top h.zoom (hok.ready b hv), Tube.forward_bot]
      exact p.acc_mono w _ hs

  · have hl' := hg.live.not.mp hl
    rw [K.child_exit _ _ _ hl, K.child_exit _ _ _ hl']
    have hx : x a ≠ x' a :=
      fun e => hne (Prod.ext ((he.win hl).trans (he'.win hl').symm) e)
    cases a using Fin.cases
    · exact (hl Live.zero).elim
    · exact hp.back_apart h.zoom hx

end OK
end Kit
end OAI.NumberTheory.Langlands.Search.Tile
