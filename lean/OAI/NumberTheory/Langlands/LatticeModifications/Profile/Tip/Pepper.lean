module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Square.Grain
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.VertexData.Silk
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip.JointsTrip

/-! ## Applying ink to silk -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip

open Exchange VertexData pair
open Gauge (matrix)

variable {p n : ℕ} [Fact p.Prime] {E A : Type} [CommRing A] {P : Profile n E}
    {t : P.Tip} {a : TipData n E} (h : t.info = some a)
    {x : P.VertexData (WittVector p A)}
    {y : t.dst.VertexData (WittVector p A)}
    (J : t.Joins (fun _ => (p : WittVector p A)) x y)

local notation "j" => Tip.fst t h
local notation "l" => Tip.snd t h
local notation "r" => Tip.fst (Tip.symm t) (Tip.symm_some t h)
local notation "W" => WittVector p A
local notation "G" => Ghost p A
local notation "φ" => algebraMap W G
local notation "z" => Lat.power p A 1
local notation "dx" => Step.diag (TipData.x a) z
local notation "dy" => Step.diag (TipData.y a) z
local notation "d" => Tip.square t h x y
local notation "u" => Exchange.Square.map d φ
local notation "e" => Step.factor (TipData.y a)


private lemma ghost_p : φ p = (z).val := by rw [map_natCast,Lat.power_one]

include J

private lemma meet : x.walker (j).castSucc = y.walker (r).castSucc := by
  have joins := J.map φ (w := fun _ => (z).val) fun _ => ghost_p
  have k : t.Keeps (j).castSucc := by simp [t.keeps_some h,fst]
  exact (joins.travel («z» := fun _ => z) (w := fun _ => z)
    (fun _ => rfl) (j).castSucc k).1 (wind_left h)

private lemma anchor :
    ∃ f, x.silk l true = (f * dx * (u).g) e ∧
      y.silk r true = (f * (u).a) e := by
  refine ⟨x.walker (j).castSucc * Gauge.map φ (x.before (.inl j)), ?_, ?_⟩
  · rw [silk,crown,show (l).castSucc = (j).succ from rfl,
      walker_succ,t.word_snd h,t.word_fst h]
    rfl
  · rw [silk,crown,t.symm.word_fst (t.symm_some h),meet h J]
    unfold Square.map square
    dsimp only
    rw [map_mul,map_inv,mul_assoc,mul_inv_cancel_left]
    rfl

lemma Joins.ink_in :
    ink p a.x true • (y.silk r true).val =
      (x.silk l true).val * (φ).mapMatrix ((d).K' a.x p e) := by
  obtain ⟨f,hx,hy⟩ := anchor h J
  have eq := Square.ink_in p z Lat.power_one a.x u f
  rw [← ghost_p,Square.ink_K'_map] at eq
  rw [hx,hy]
  exact congrFun eq e

lemma Joins.ink_out :
    ink p a.x false • (x.silk l false).val =
      (y.silk r false).val * (φ).mapMatrix ((d).T a.x p e) := by
  obtain ⟨f,hx,hy⟩ := anchor h J
  have valid : (u).Valid a.x a.y (z).val (z).val := by
    rw [← ghost_p]
    exact (J.valid h).map φ
  have eq := Square.ink_out p z Lat.power_one valid f
  rw [← ghost_p,Square.ink_T_map] at eq
  rw [silk_out,silk_out,hx,hy,t.word_snd h,t.symm.word_fst (t.symm_some h)]
  exact congrFun eq e

end OAI.NumberTheory.Langlands.LatticeModifications.Profile.Tip
