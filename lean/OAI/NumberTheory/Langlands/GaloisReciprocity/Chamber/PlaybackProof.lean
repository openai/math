module
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Playback
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Playback.TunePlot
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-! # Playback proof from the signal estimates -/
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
open Pitch Filter Real
variable {E : Type} [Field E] [NumberField E]
variable {I : Type} {U : UFrame I}

namespace Playback
open _root_.NumberField Player

variable {m : Modem E} {n : ℕ} {S : Set Nat.Primes}


variable {s : Scale} {P : m.Kit n S} {g : Geo} {b : Broadcast m g}
variable (r : Room P.A n s) (h : b.OK P s)
    {k : m.Console s} (live : m.Live s k)

include r h

include live in
lemma press : (Player.mk b.toSongbook k).Press S := by
  intro L H hL hH w hw
  have hp : w.p ∈ S := hw.mem
  obtain ⟨z,j,hz,hu,h₁,h₂⟩ := hw.shift
  have hz := r.low_field hL hz
  have hu := Room.high_field hH hu
  have log : logPrime w.p ≤ s.M^79 := by
    apply le_trans _ r.two_scans
    simp at hu
    unfold logPrime
    linarith [(abs_le.mp hz).1,(abs_le.mp hu).2]
  have bound := P.bound_C hp 1
  have integ : IsIntegral ℤ (P.C w.p 1 : E) := by
    simpa using bound.integral
  let x : 𝓞 E := ⟨_,integ⟩
  refine ⟨m.lift s (m.θ.int x),?_⟩
  have small := (price_paid bound (r.pressure w.p log)).paid.small
  have hc := clap h hp j z 1 (hz.trans r.scanned) (by
    simpa [step] using hu.trans r.scanned)
  simp only [step,zpow_one,h₁,h₂] at hc
  exact live.press x small _ _ hc


include live in
lemma interaction : (Player.mk b.toSongbook k).Interaction S P.c := by
  intro p hp hl B hb i hi
  refine ⟨m.lift s (P.C p (-i)),?_,?_⟩
  · exact (m.pack_lift ..).trans ((P.reduce_C hp _).trans (P.even_c hp _))
  have ht := price_tuned (P.bound_C hp (-i))
    (r.shift p hl _ (by simpa using r.index' hi))
  intro τ htau
  obtain ⟨z,j,hz,hτ⟩ := htau
  have hz := r.mid_field hb hz
  have hc := clap_back h hp j z i (hz.trans r.scanned) (r.step_field hl hz (r.index' hi))
  have h₀ : g.C.tag z = τ 0 := by simpa [step] using hτ 0
  rw [hτ,h₀] at hc
  exact live.cross _ ht _ _ hc

lemma bridge (stack : m.Chorus s (Fin n) k) :
    (Player.mk b.toSongbook k).Bridge n S := by
  intro p hp hl B hb i j hi hj hd
  let W := P.B p ^ (j-i)
  let v : (Matrix (Fin n) (Fin n) (m.Mark s))ˣ :=
    Units.map ((m.lift s).mapMatrix).toMonoidHom W
  refine ⟨v,?_,?_⟩
  · calc
      _ = (m.digitMap).mapMatrix W.val := by ext; rfl
      _ = _ := Inverse.reduction_pow_one _ _ hd
  intro τ ht l
  obtain ⟨z,a,hz,hτ⟩ := ht
  have hz := r.mid_field hb hz
  have hr (l : ℤ) (hl' : |(l:ℝ)| ≤ 2*s.M^72) :
      Tunes s (b.α (step g.K p a z l)) (b.a (τ l)) := by
    rw [← hτ]; exact h.row _ (r.step_field hl hz hl')
  have he := row_step h hp a z j (j-i) l
  rw [show j - (j-i) = i by ring] at he
  have hd' : |((j-i : ℤ) : ℝ)| ≤ 2*s.M^72 := by
    rw [Int.cast_sub,two_mul]
    exact (abs_sub ..).trans (add_le_add hj hi)
  have rhyme : m.Rhyme s .broad (W.val l) (b.a (τ (i-l.val)))
      (fun u : Fin n => b.a (τ (j-u.val))) :=
    ⟨fun _ => price_tuned (P.bound_B hp _ _ _) (r.shift p hl _ hd'),
      _,_,hr _ (r.index hi l),fun u => hr _ (r.index hj u),he⟩
  exact stack.row rhyme

def branch (d : Side) {X : Type} (x y : X) := if d = .low then x else y

lemma recall_rhyme (hn : 0 < n) {B} (hb : s.Mid B) (d : Side)
    (f : Forum g) (hf : f.Valid s d B) (hp : f.p ∈ S) :
    let t := branch d b.a b.b
    ∃ x : Beats n → m.θ.Local,
      (∀ j, m.lift s (x j) = 0 ∨ IsUnit (m.lift s (x j))) ∧
      (∀ i, m.Rhyme s (branch d .sharp .broad) x
        (t (f.addr 0 i)) (fun j => t (f.addr (tick j) i))) := by
  intro t
  let p := f.p
  let W := (P.B p ^ (-2 : ℤ)).val (⟨0,hn⟩ : Fin n)
  have hbnd : price P.A p (-2) ≤ (branch d Channel.sharp Channel.broad).budget s := by
    cases d
    · exact r.low_cost hf.range
    · exact r.high_cost hf.range
  choose y sum hu ht using fun j : Fin n =>
    pieces (x := W j) (P.bound_B hp _ _ _) hbnd
  refine ⟨fun j => y j.1 j.2,fun j => ht j.1 j.2,fun i => ?_⟩
  obtain ⟨z,a,hz,h₀,hg⟩ := hf.align i
  let t' := branch d b.α b.β
  have tunes (z : g.K.Z) (hz : |z.1.toAdd| ≤ s.M^78) :
      Tunes s (t' z) (t (g.C.tag z)) := by
    cases d
    · exact h.row z (hz.trans r.scanned)
    · exact h.col z (hz.trans r.scanned)
  rw [← h₀]
  let β (j : Fin n) := t' (step g.K p a z (signed d (2+j.val)))
  refine ⟨fun j => hu _ _,_,fun j => β j.1,tunes z (r.mid_field hb hz),?_,?_⟩
  · intro j
    have lo : 2 ≤ tick j := Nat.le_add_right ..
    have hi : tick j ≤ s.m := by unfold tick; have := r.late; omega
    obtain ⟨hm,ht⟩ := hg (tick j) (by omega) hi
    change Tunes s _ (t (f.addr (tick j) i))
    rw [← ht]
    refine tunes (step g.K f.p a z _) ?_
    have rem := hf.remote lo hi
    cases d
    · exact r.low_field rem hm
    · exact Room.high_field rem hm
  · have he : t' z = ∑ j, m.θ.real (W j) • β j := by
      cases d
      · exact row_center h hp a z hn
      · exact col_center h hp a z hn
    rw [he,Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    change _ = ∑ i, m.θ.real (y j i) • β j
    rw [← sum,map_sum,Finset.sum_smul]


lemma recall (hn : 0 < n) (beats : m.Chorus s (Beats n) k) :
    (Player.mk b.toSongbook k).Recall n S where
  row hB f hf hp := by
    obtain ⟨x,hx,hr⟩ := recall_rhyme r h hn hB .low f hf hp
    exact ⟨m.lift s ∘ x,hx,fun i => beats.row (hr i)⟩
  col hB f hf hp := by
    obtain ⟨x,hx,hr⟩ := recall_rhyme r h hn hB .high f hf hp
    exact ⟨m.lift s ∘ x,hx,fun i => beats.col (hr i)⟩

end Playback
open Playback

public theorem playback [Music] : Playback where
  play := by
    intro E _ _ m n S P I U s g b hn hb
    obtain ⟨k,hl,hc⟩ := Music.play m s
    refine ⟨k,?_⟩
    filter_upwards [hb,hl,hc (Fin n),hc (Player.Beats n),room P.A n s]
      with i h l a c r
    exact ⟨h.sound,l,press r h l,recall r h hn c,bridge r h a,interaction r h l⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
