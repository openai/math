module

public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Cabins

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open DeskTheory Encoder Spectrum NumberField
open Flow (Test Read)

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [IsGalois ℚ K]
    {S : Scene} {T : Tripods S} {P : Setup F S} {α β : Type}

open Real

namespace Console

variable (P K T)

structure State (Ω : Type) where
  Sym : Type
  x : Desk P Sym
  cabins : Cabins Ω Sym

abbrev machine (Ω : Type) : Game K where
  Ω := Ω
  State := State P Ω
  sees p := {w | ∃ v, ∃ s : Station K T p.x v, ∃ g h, s.watch g h = w ∧
      ∀ a, g a ∈ p.cabins.room (s.sym a)}
  Step p q c := ∃ prev, p.cabins.Restrict q.cabins prev ∧ Step K T p.x q.x prev c
  narrower := by
    rintro p q c ⟨prev,e,k⟩ _ ⟨v,s,g,h,rfl,t⟩
    exact ⟨v,s.post k.carry,g,h,rfl,fun a => e _ (t a)⟩
  refl p := ⟨id,p.cabins.refl,Step.refl⟩
  mono := by
    rintro _ _ _ _ ⟨prev,e,k⟩ h
    exact ⟨prev,e,k.mono h⟩
  add := by
    rintro _ _ _ _ _ ⟨_,e,k⟩ ⟨_,e',k'⟩
    exact ⟨_,e.trans e',k.trans k'⟩

variable [Angular P] [Grading P]

instance runs (Ω : Type) : (machine K T P Ω).Live where
  compact := by
    intro g x hg hx l p
    obtain ⟨d,rfl⟩ := hx.pad
    obtain ⟨c,e,f,eq⟩ := p.cabins.thin d
    obtain ⟨y,k,b⟩ := Step.compact K T hg p.x l f
    refine ⟨⟨_,y,c⟩, ⟨id,e,k⟩, ?_⟩
    intro U sub w hw
    obtain ⟨v,s,r,h,rfl,pick⟩ := sub hw
    change s.u.R.Slope _ _ (s.u.tune (Pad.read K ∘ d ∘ r))
    rw [show d ∘ r = f ∘ s.sym from funext fun a => eq _ _ (pick a)]
    exact b.slope s _
  split := by
    intro g x hg hx l t p
    obtain ⟨d,rfl⟩ := hx.pad
    obtain ⟨c,e,f,eq⟩ := p.cabins.thin d
    obtain ⟨y,k,b,b'⟩ := Step.split K T hg p.x l f t
    obtain ⟨c',e'⟩ := c.divide (Pad (exp (8*g)))
    refine ⟨⟨_,y,c'⟩, ⟨Prod.snd,e.trans e',k⟩, ?_⟩
    have := Pad.ne (exp_pos (8*g)).le
    obtain ⟨d',eq'⟩ := c'.extend Prod.fst
    intro U sub
    have hu := Pad.integer (K := K) d'
    refine ⟨Pad.read K ∘ d', Pad.read K ∘ d - Pad.read K ∘ d', add_sub_cancel ..,
      hu.mono (by cash),((hx.mono (by cash)).sub hu).mono (by cash),?_⟩
    intro w hw
    obtain ⟨v,s,r,h,rfl,pick⟩ := sub hw
    have pad : d' ∘ r = Prod.fst ∘ s.sym := funext fun a => eq' _ _ (pick a)
    constructor
    · change s.u.R.Slope _ _ (s.u.tune (Pad.read K ∘ d' ∘ r))
      rw [pad]; exact b.slope s _

    · have input : d ∘ r = f ∘ Prod.snd ∘ s.sym :=
        funext fun a => eq _ _ (e' _ (pick a))
      change s.u.R.Slope _ _ (s.u.tune (Pad.read K ∘ d ∘ r - Pad.read K ∘ d' ∘ r))
      rw [pad,input]
      convert b'.slope s (Pad.read K) using 2
      ext
      exact (Pad.read_sub ..).symm

theorem supply : Games K T P := by
  intro α x
  let start : Cabins (α × ℕ) α := ⟨.refl _⟩
  let G := machine K T P (α × ℕ)
  refine ⟨{ G := G, live := runs .., base := Prod.fst,
            section_ := ⟨fun i => (i,0), rfl⟩, play := ?_ }⟩
  intro a b task lt win
  obtain ⟨⟨β,z,c⟩,⟨prev,e,k⟩,done⟩ := win ⟨_,x,start⟩
  obtain ⟨y,m,safe⟩ := Step.ground K T z (sub_pos.mpr lt)
  let r (i : β) := c.seat (i,0)
  have pick i : r i ∈ c.room i := ⟨0,rfl⟩
  have base : Prod.fst ∘ r = prev := by
    funext i
    obtain ⟨_,h⟩ := e i (pick i)
    exact congrArg Prod.fst h.symm
  refine ⟨β,y,r,_,by rw [base]; exact (k.trans m).mono (by cash),
    done _ Set.Subset.rfl, ?_⟩
  intro v s
  have h : s.Safe (r ∘ s.sym) := fun f => safe v s (f ∘ r)
  exact ⟨h,v,s.post m.carry, r ∘ s.sym,h,rfl,fun _ => pick _⟩

end Console

end OAI.NumberTheory.RankCircuits.Sharp
