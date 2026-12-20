module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Selector

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Stage Encoder

variable {K : Type} [Field K] {R : Stage K} {l : Line}

/-- Instructions for successive cuts. -/
inductive Cuts
  | high (l : Line) (a : ℝ)
  | box (l : Line) (a b : ℝ)
  | thenDo (u v : Cuts)

namespace Cuts

def length : Cuts → ℕ
  | .thenDo u v => u.length + v.length
  | .high .. | .box .. => 1

lemma pos (u : Cuts) : 1 ≤ u.length := by
  induction u <;> unfold length <;> omega

def Over : Cuts → Axis → Prop
  | .high l _, i | .box l _ _, i => l.axis = i
  | .thenDo u v, i => u.Over i ∧ v.Over i

def act (R : Stage K) : Cuts → (R.A →ₗ[K] R.A)
  | .high l a => R.high l a
  | .box l a b => R.box l a b
  | .thenDo u v => (v.act R).comp (u.act R)

variable (u : Cuts) {x : R.A}

lemma lin : R.Lin (u.act R) := by
  induction u with
  | high => exact .high _ _
  | box => exact lin_box _ _ _
  | thenDo _ _ h g => exact g.comp h

lemma port {P : R.Port} (h : P.All) : ∀ {x}, P x → P (u.act R x) := by
  induction u with
  | high => exact fun hx => hx.high (h _) _
  | box => exact fun hx => hx.box (h _) _ _
  | thenDo _ _ f g => exact fun hx => g (f hx)

lemma rate {r} (hx : R.Rate r x) : R.Rate r (u.act R x) :=
  ⟨u.port ge_all hx.ge,u.port le_all hx.le⟩

variable {u : Cuts} {i : Axis}

lemma Over.mark (hu : u.Over i) (hi : l.axis ≠ i) {a} :
    ∀ {x}, R.Mark l a x → R.Mark l a (u.act R x) := by
  induction u with
  | high m a =>
    have hl : l.axis ≠ m.axis := fun e => hi (e.trans hu)
    exact fun {_} hx => hx.high (mark_safe (.diff hl)) _
  | box m a b =>
    have hl : l.axis ≠ m.axis := fun e => hi (e.trans hu)
    exact fun {_} hx => hx.box (mark_safe (.diff hl)) _ _
  | thenDo _ _ f g => exact fun hx => g hu.2 (f hu.1 hx)

lemma Over.comm (hu : u.Over i) (hi : l.axis ≠ i) (t) :
    Function.Commute (R.high l t) (u.act R) := by
  induction u with
  | high => exact R.high_high (.diff (fun e => hi (e.trans hu))) _ _
  | box m a b =>
    have h : l.Compatible m := .diff (fun e => hi (e.trans hu))
    intro x
    rw [act,box_def,box_def,map_sub,R.high_high h _ _ _,R.high_high h _ _ _]
  | thenDo _ _ f g => exact (g hu.2).comp_right (f hu.1)

lemma Over.comm_box (hu : u.Over i) (hi : l.axis ≠ i) (a b) :
    Function.Commute (R.box l a b) (u.act R) := by
  intro x
  rw [box_def,box_def,map_sub,hu.comm hi a _, hu.comm hi b _]

end Cuts

namespace Watch

variable {Ω : Type}

/-- Signal realization on positive slices. -/
abbrev Reads (w : Watch K Ω) (u : Cuts) (x y : Ω → K) :=
  w.R.Matches (u.act w.R) (w.e x) (w.e y)

variable {w : Watch K Ω} {u v : Cuts} {x y z : Ω → K}

lemma Reads.chain (h : w.Reads u x y) (g : w.Reads v y z) :
    w.Reads (.thenDo u v) x z :=
  fun p => (g p).trans (congrArg (v.act _) (h p))

lemma Reads.mark (h : w.Reads u x y) {i} (hu : u.Over i) (hi : l.axis ≠ i) {a}
    (hx : w.Slope l a x) : w.Slope l a y := by
  intro p; rw [h p]; exact hu.mark hi (hx p)

end Watch

namespace Game

variable (G : Game K) [G.Live] {z : Zoom K} {C g a : ℝ} {x : G.Signal}

/-- Cut realization. -/
theorem read (hf : Fuel z C) (hg : 32 ≤ g) (hx : Width z a x) (u : Cuts) :
    G.Get g (fun U =>
      ∃ y : G.Signal, Width z (a + C*(g+u.length+1)*u.length) y ∧
        ∀ w ∈ U, w.Reads u x y) := by
  have hC := hf.big
  induction u generalizing g a x with
  | high l t =>
    refine (G.take hf hg hx l t).map ?_
    rintro U ⟨y,hy,h⟩
    exact ⟨y,hy.mono (by rw [Cuts.length]; cash),h⟩
  | box l s t =>
    have hg' : 32 ≤ g+1 := by cash
    refine ((G.take hf hg' hx l s).both (G.take hf hg' hx l t) le_rfl le_rfl).map ?_
    rintro U ⟨⟨y,hy,h⟩,y',hy',h'⟩
    refine ⟨y-y',(hy.sub hy').mono (by rw [Cuts.length]; cash),?_⟩

    intro w hw
    rw [Watch.Reads,map_sub]; exact (h w hw).diff (h' w hw)
  | thenDo u v ih jh =>
    have hg' : 32 ≤ g+1 := by cash
    refine (ih hg' hx).bind le_rfl ?_
    rintro U ⟨y,hy,h⟩
    refine (jh hg' hy).map ?_
    rintro V ⟨d,hd,t⟩ sub
    exact ⟨d,hd.mono (by rw [Cuts.length]; cash [u.pos,v.pos]),
      fun w hw => (h w (sub hw)).chain (t w hw)⟩

end Game
end OAI.NumberTheory.RankCircuits.Sharp
