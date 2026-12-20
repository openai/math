module

public import OAI.NumberTheory.RankCircuits.LT.Outer.Stages
public import OAI.NumberTheory.RankCircuits.LT.Whit.Whistle
public import OAI.NumberTheory.RankCircuits.LT.Outer.Center
public import OAI.NumberTheory.RankCircuits.LT.Outer.Satellite

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Outer

open Nat (Primes)
open XL Gal North Seed Filter Topology
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
variable {o : Oct} {S : Set Primes} {a : Tones K}
variable {t : Flight ℚ K}
variable {η : (Ade ℚ)ˣ →* ℂ} {b : Tones ℚ}

lemma reply_low (k : Land K inside) (two : t.d = 2) (ta : Tune S a)
    (mid : Mid o S a) (d : t.Down S a η b)
    (p : Primes) (hp : p ∈ S) (v : Spot ℚ (some p)) :
    o.Reply (fr p) (η v.P) (b p v) := by
  obtain ⟨w,rfl⟩ := Spot.under_surjective t.i v
  have guest := mid p hp w
  rw [d.tone p hp,Flight.stretch,k.split_rat (ta.good _ hp)] at guest
  constructor
  · intro q; rw [ite_eq_left (o.quats_inside q),adams_one] at guest
    exact guest.raw q
  · intro h; rw [ite_eq_left h,adams_one] at guest; exact guest.cube h
  · intro h; rw [ite_eq_right h,two,adams_two,mul_comm _ 2] at guest
    rw [sq]; exact guest.out h

private lemma square (two : t.d = 2) (norm : ∀ y, η (t.NAU y) = 1) : η ^ 2 = 1 := by
  ext x
  rw [MonoidHom.pow_apply, ← map_pow,← two]
  have : t.NAU (Ade.mapU t.i x) = x ^ t.d := Units.ext (t.NA_i _)
  rw [← this,norm]
  rfl

private lemma arch_minus (v : Spot ℚ none) : v.place.postU (-1) = Ade.postU none (-1) := by
  have e : v.post (-1) = -1 := by
    apply B.ext_spot
    intro w
    rw [Subsingleton.elim w v,Spot.read_post,map_neg,map_one]
  exact Units.ext (congrArg (Ade.post none) e)

lemma identify [CFT.Global] (k : Land K inside) (two : t.d = 2)
    (d : t.Down S a η b) (ne : ∃ x, η x ≠ 1) :
    (∀ v : Spot ℚ none, η (v.place.postU (-1)) = -1) ∧
    ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p), η v.P = sign (fr p) := by
  have sp : ∀ᶠ p in cofinite, ∀ v : Spot ℚ (some p), t.Split v ↔ p.val % 3 = 1 := by
    filter_upwards [good_late K,eventually_cofinite_ne trio] with p good n v
    rw [k.split_rat good,fr_inside n]
  obtain ⟨a,z⟩ := CFT.Global.tri t two sp η d.occurs.continuous d.occurs.principal d.norm ne
  refine ⟨fun v => by rw [arch_minus,a],?_⟩
  filter_upwards [good_late K,z] with p good e v
  rw [e,k.split_rat good]
  split
  · exact (sign_in ‹_›).symm
  · exact (sign_out ‹_›).symm

theorem Plateau.satellite [Scout] [CFT.Global] [Descent] [Whistle] [PadLaw]
    (pl : Plateau) : Satellite := by
  intro o
  obtain ⟨K,f,n,k⟩ := land inside inside_open
  obtain ⟨t,two,guide⟩ := k.quadratic
  obtain ⟨S,a,ta,mid⟩ := pl o K k
  obtain ⟨η,b,d⟩ := Descent.descend (ta.summit guide)
  have r := reply_low k two ta mid d
  let y (p : Primes) := b p default
  have occ : Occurs S η (fun p _ => y p) := d.occurs.recut Set.Subset.rfl
    (fun p _ _ => congrArg (b p) (Subsingleton.elim _ _))
  have nontriv : ∃ x, η x ≠ 1 := by
    by_contra! triv
    obtain ⟨_,_,_,pads,_⟩ := PadLaw.paired t guide S ta.cofin
    apply o.center ta.cofin (Whistle.band ta.cofin occ pads)
    filter_upwards [ta.cofin] with p hp
    simpa only [triv] using r p hp default
  obtain ⟨odd,ez⟩ := identify k two d nontriv
  let S' := {p | p ∈ S ∧ p ≠ trio ∧ ∀ v : Spot ℚ (some p), η v.P = sign (fr p)}
  have cof : S' ∈ cofinite := inter_mem ta.cofin (inter_mem (eventually_cofinite_ne _) ez)
  obtain ⟨_,_,_,pads,_⟩ := PadLaw.paired t guide S' cof
  refine ⟨y,S',⟨cof,fun h => h.2.1 rfl, fun p h => ?_⟩,
    Whistle.goodOne cof (occ.recut (fun _ h => h.1) (by intros; rfl)) pads
      (square two d.norm) odd ?_⟩
  · simpa only [h.2.2] using! r p h.1 default
  · intro p h v
    exact (h.2.2 v).trans ((sign_frob h.2.1).trans (tri_eq _).symm)

end OAI.NumberTheory.RankCircuits.LT.Outer
