module
public import OAI.NumberTheory.RankCircuits.LT.Match.Clef
public import OAI.NumberTheory.RankCircuits.LT.Whit.Lyric
public import OAI.NumberTheory.RankCircuits.LT.CFT.Seam
import OAI.NumberTheory.RankCircuits.LT.Base.Dial

/-! Cubic descent uniqueness via twisting. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {S : Set Nat.Primes} {t : Flight F E}

variable {a : Tones E} {ω χ : (Ade F)ˣ →* ℂ} {b : Tones F}

private lemma exponent (n : ∀ x, χ (t.NAU x) = 1) : χ ^ t.d = 1 := by
  ext x
  rw [MonoidHom.pow_apply, ← map_pow, ← t.NAU_map, n]
  rfl

lemma twist [Lyric] [CFT.Post] (h : t.Summit S a) (d : t.Down S a ω b)
    (c : Continuous χ) (principal : ∀ x, χ (Ade.diagU x) = 1)
    (n : ∀ x, χ (t.NAU x) = 1) :
    t.Down S a (ω * χ^2) (fun p v => χ v.P * b p v) where
  occurs := Lyric.twist d.occurs χ c t.d t.prime.pos (exponent n) principal (by
    intro p hp v z hz
    obtain ⟨w,e⟩ := Spot.under_surjective t.i v
    obtain ⟨y,hy,hy'⟩ := CFT.Post.unit t e (h.good p hp) z hz
    have ny : y ≠ 0 := norm_pos_iff.mp (hy'.symm ▸ one_pos)
    have k : t.NAU (w.place.postU (Units.mk0 y ny)) = v.place.postU z := Units.ext (by
      change Ade.normMap _ (w.place.post y) = v.place.post _
      rw [Ade.normMap_spot t.i e, hy])
    rw [← k, n])
  norm x := by rw [MonoidHom.mul_apply, MonoidHom.pow_apply, d.norm, n, one_pow, one_mul]
  tone p hp w := by
    have k := n w.P
    rw [t.NAU_P (w:=w) rfl,map_pow] at k
    rw [MonoidHom.mul_apply, MonoidHom.pow_apply, mul_comm (ω _), adams_scale,
        k, one_mul]
    exact d.tone p hp w

private lemma crowd (B : Bundle t S a) (hd : t.d = 3)
    {b c u v : Tones F} {χ ψ : (Ade F)ˣ →* ℂ}
    (p : t.Down S a 1 b) (q : t.Down S a 1 c)
    (r : t.Down S a χ u) (s : t.Down S a ψ v)
    (x : χ ≠ 1) (y : ψ ≠ 1) (z : ψ ≠ χ) :
    Line.pack S 1 b = Line.pack S 1 c := by
  by_contra ne
  have small := B.small {.pack S ψ v, .pack S χ u, .pack S 1 b, .pack S 1 c} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl|rfl)
    · exact ⟨_,_,s,rfl⟩
    · exact ⟨_,_,r,rfl⟩
    · exact ⟨_,_,p,rfl⟩
    · exact ⟨_,_,q,rfl⟩)
  rw [hd, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] at small
  · omega
  · exact Finset.mem_singleton.not.mpr ne
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e|e) <;> exact x (congrArg Line.center e)
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e|e|e)
    · exact z (congrArg Line.center e)
    · exact y (congrArg Line.center e)
    · exact y (congrArg Line.center e)

theorem Bundle.cubic [Lyric] [CFT.Post] [CFT.Global] (B : Bundle t S a)
    (h : t.Summit S a) (hd : t.d = 3) :
    ∃ b, t.Down S a 1 b ∧
      ∀ b', t.Down S a 1 b' → ∀ p ∈ S, ∀ v, b' p v = b p v := by
  obtain ⟨ω,g,d⟩ := B.descend
  have f := twist h d d.occurs.continuous d.occurs.principal d.norm
  rw [← pow_succ', show 2+1=t.d from hd.symm, exponent d.norm] at f
  refine ⟨_,f, ?_⟩
  intro b db p hp v
  obtain ⟨χ,c,r,n,-,x,hx⟩ := CFT.Global.normCharacter t
  have u := twist h f c r n
  rw [one_mul] at u
  have w := twist h u c r n
  have k : χ^2 * χ = 1 := by rw [← pow_succ, show 2+1=t.d from hd.symm, exponent n]
  have kk : χ^2 * χ^2 = χ := by
    nth_rw 2 [sq]
    rw [← mul_assoc, k, one_mul]
  rw [kk] at w
  have ne : χ ≠ 1 := fun e => hx (DFunLike.congr_fun e x)
  have sqne : χ^2 ≠ 1 := by
    intro e
    rw [e,one_mul] at k
    exact ne k
  have eq := crowd B hd db f u w sqne ne (by
    intro e
    exact sqne (by rw [sq]; exact (congrArg (·*χ) e).trans k))
  exact congrArg (fun l => Line.tone l ⟨p,hp,v⟩) eq

end OAI.NumberTheory.RankCircuits.LT.Match
