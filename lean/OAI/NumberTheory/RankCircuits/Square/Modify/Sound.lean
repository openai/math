/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.Modify.Defs
public import OAI.NumberTheory.RankCircuits.Square.Budget

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096
open scoped HX.Sizes

namespace Curve
open Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} [H.Rolls] {t : Roof G} {W : Curve C H t.double}
  {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj} {p : HPrime}

variable [W.Sound]

namespace Cover

omit [W.Sound] in
@[elab_as_elim] theorem ind
    {motive : W.modified.Bundle X X' → Prop}
    (label : ∀ a : Cover W X X', motive a.label)
    (a : W.modified.Bundle X X') : motive a := label a

variable (a : Cover W X X')

theorem gain_bot : a.gain ⊥ = 0 := by
  unfold gain
  rw [Scale.sumOn_congr t.pays (a.legal_gains ⊥)
    (g:=fun _ => 0) (by legal) (fun p hp => by
      simp [gainAt, a.root.red_bot (t.only hp), Portal.cross])]
  simp

theorem mod_gain (U : X.Sub) : t.r.Mod (a.gain U) := by
  refine budget_sumOn t.pays ?_ (a.legal_gains U)
  intro p hp
  have h : t.r.Mod (a.hot p).dim := a.root.mod_dim_hot (t.only hp)
  have hu : t.r.Mod U.dim := a.root.mod_sub_dim U
  unfold gainAt
  rtrop

variable [W.IsFree]

omit [W.Sound] in
theorem free_red_doubled (hp : p ∈ t.primes) (U : X.Sub) :
    (a.root.red p U).Free (2 * G.res t.bar) U.dim := by
  rw [← t.res_double]
  exact a.root.free_red hp U

theorem free_doubled (hp : p ∈ t.primes) :
    (a.hot p).Free (2 * G.res t.bar) X.dim := by
  rw [← t.res_double]
  exact a.root.free hp

end Cover

variable [W.IsFree]

instance : W.modified.IsFree where
  free_red a p hp U := by
    exact (a.valid hp).free_send (a.free_doubled hp) (a.free_red_doubled hp U)

instance : W.modified.Sound where
  mod_dim a := by
    exact a.root.mod_dim
  mark_bot a := by
    induction a using Cover.ind with | label a =>
    simp [Cover.mark_label,a.gain_bot]
  mark_top a := by
    induction a using Cover.ind with | label a =>
    rw [a.mark_label]
    have : t.r.Mod (a.root.mark ⊤) := a.root.mark_top
    rtrop [a.mod_gain ⊤]
  mark_upper a U := by
    induction a using Cover.ind with | label a =>
    rw [a.mark_label]
    have : t.r.Mod (max (a.root.mark U) 0) := a.root.mark_upper U
    rtrop [a.mod_gain U]
  red_top a p hp := by
    induction a using Cover.ind with | label a =>
    rw [a.red_label,a.root.red_top hp]
    exact (a.way _).send_top (a.valid hp).surjective
  dim_red a p hp U := (a.free_red hp U).dim
  red_mono a p hp := by
    exact (a.way _).send_mono.comp (a.root.red_mono hp)
  arrow_zero a b := by
    exact a.arrow b (a.root.arrow_zero b.root) (fun _ _ => Portal.maps_zero ..)
  arrow_id a := by
    exact a.arrow a a.root.arrow_id (fun _ _ => Portal.maps_id ..)
  arrow_add hf hg := by
    obtain ⟨_,hf,ef⟩ := hf
    obtain ⟨_,hg,eg⟩ := hg
    exact ⟨_, hf.add hg, fun p hp => (ef p hp).add (eg p hp)⟩
  arrow_neg hf := by
    obtain ⟨_,hf,ef⟩ := hf
    exact ⟨_, hf.neg, fun p hp => (ef p hp).neg⟩
  arrow_comp hg hf := by
    obtain ⟨_,hf,ef⟩ := hf
    obtain ⟨_,hg,eg⟩ := hg
    exact ⟨_, hg.comp hf, fun p hp => (eg p hp).comp (ef p hp)⟩
  arrow_inl a b := by
    exact ⟨_, a.root.arrow_inl b.root, fun p _ => (a.way p).maps_inl (b.way p)⟩
  arrow_inr a b := by
    exact ⟨_, a.root.arrow_inr b.root, fun p _ => (a.way p).maps_inr (b.way p)⟩
  arrow_fst a b := by
    exact ⟨_, a.root.arrow_fst b.root, fun p _ => (a.way p).maps_fst (b.way p)⟩
  arrow_snd a b := by
    exact ⟨_, a.root.arrow_snd b.root, fun p _ => (a.way p).maps_snd (b.way p)⟩
  arrow_red hf p hp U := by
    obtain ⟨_,hf,ef⟩ := hf
    exact (ef p hp).image (hf.red hp U)

namespace Cover

variable (a : Cover W X X') (b : Cover W Y Y')

theorem spec {f g f'} (h : a.root.Spec b.root p f g)
    (hp : (a.way p).Maps (b.way p) g f') :
    a.label.Spec b.label p f f' := by
  apply Spec.of_le (t:=t) h.mem
  rw [prod_label, red_label]
  change ((a.way p).prod (b.way p)).send
    ((a.root ×ᵥ b.root).red p f.graph) ≤ _
  rw [h.graph, Sub.le_iff]
  intro x' hx'
  obtain ⟨x,hx,e⟩ := (Portal.mem_send ..).mp hx'
  obtain ⟨e₁,e₂⟩ := (Portal.sees_prod ..).mp e
  exact Hom.mem_graph.mpr
    ((hp e₁).unique (b.valid h.mem).injective (by rwa [Hom.mem_graph.mp hx]))

end Cover
end Curve
end OAI.NumberTheory.RankCircuits.Square
