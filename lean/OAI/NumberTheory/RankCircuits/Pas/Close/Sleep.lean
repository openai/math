/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Pas.Close.Bank

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
set_option synthInstance.maxSize 4096
namespace Assembly.Cab
variable [PlaceAPI]
open Shore
variable {z : Archive} {F : Cab z} {s : Slot} {p : HPrime} {q r : HParam}
variable {m e : ℕˢ} {t : ℤˢ}
local notation "Axis" n:max => HP z.Spect (HFin n)
variable {x : HP z.Spect (HFin m)}

variable {k : ℤˢ}
local notation "Ω" => z.main.G
local notation "emb" => z.main.engrave s p e
local notation "Y" => emb (F.lamp s q)
local notation "span" => shearBase * hsqrt s.a


namespace Sonar
variable (h : F.Sonar s p e q)
local notation "R" => h.ear.roll F.torch
local notation "G" => h.ear.gun F.torch


lemma toll_bound (hm : Range m) (x : Axis m) :
    Soft (bite (R x (back _ m) • Y) Y) (F.shortToll s q x) := by
  have g := h.post.soft_bite h.narrow
    (h.stable_smul (F.neat_furl s x m)) h.stable
  rw [(F.caravan_furl hm.vol x (turn_size hm.limit)).engrave h.post.landing] at g
  exact g


open Compression
variable {n : ℕˢ}
include h

lemma toll_step (x : Axis (2*n))
    (m₀ : Range (2*n)) (n₀ : Range n) (thin : Thin (2*n) p e) :
    Soft (bite (emb (F.furl s x ((2*n:ℕˢ):ℤˢ) • F.lamp s q)) Y)
      (3/4 * F.shortToll s q (smallAxis x)) := by

  have pos : 0 < n := by exact_mod_cast (show 0 < (n:ℝˢ) by trop only [n₀])
  have t := turn_size m₀.limit
  rw [(F.caravan_furl m₀.vol x t).engrave h.post.landing]
  have b := h.half x pos m₀.limit thin.le t.size
    (k:=0) (by push_cast; trop only) (dvd_zero _) (by
      rw [show ((0:ℤˢ):ℝˢ) = 0 by push_cast; rfl,
        show (((2*n:ℕˢ):ℤˢ):ℝˢ) = ((2*n:ℕˢ):ℝˢ) by push_cast; rfl]
      trop only [m₀,h.good])
  rw [show iconst z.Spect (0:ℤˢ) = 0 by standardize; rfl,
    (h.ear.trio F.torch).gun_zero, one_smul] at b
  exact (Soft.direct b).trans (h.toll_bound n₀ (smallAxis x)).shrink

end Sonar

variable [SQ.Passage]

lemma asleep (F : Cab z) (hs : s.Good gS) (hn : s.ell ≺ 1) (hq : NS q)
    (hm : Bank.viable m) (high : (volLong:ℝˢ) ≼ m) (x : Axis m) :
    F.shortToll s q x ≺ 1 := by
  apply Bank.clear (z:=z) (fun m (x : Axis m) => F.shortToll s q x) (by legal)
    (by intros; unfold shortToll; trop only) _ _ hm high
  · intro m x
    have i := (F.lamp_linen (s:=s) (by trop only [hs]) hq).box.unitPt (by trop only)

    let L := (F.lamp s q).unitPt
    let U := (z.main.X s).unitView.act (F.furl s x m)
    unfold shortToll bite Flag.ntail
    rw [unit_smul]
    have d := (U L).d_triangle 0 L
    rw [Arena.Pt.d_comm 0,Arena.Pt.d_zero,Arena.Pt.d_zero,U.norm] at d
    change (U L).tail L 0 ≼ₐ[(Ω).res (Q 1300)] 1
    change L.box _ at i
    rtrop only [d,i.norm_sq,(U L).tail_le_d L,(z.main.X s).mass_unitView_le]
  · intro n k v x
    obtain ⟨_,pool,g⟩ := F.catches hs hn hq
    obtain ⟨p,hp,a⟩ := F.toll_paid hs hn k.2 x hq pool
    have r := (g p hp).seeping k.2
    exact a.trans (r.toll_step x k.2 v.2 (thin_seep k.2 r.packet))



namespace Sonar
variable (h : F.Sonar s p e q)
local notation "R" => h.ear.roll F.torch
local notation "G" => h.ear.gun F.torch


private lemma hit_bit {n} (x : Axis (2*n))
    (len : 2*n = volLong) (vn : Bank.viable n)
    (thin : Thin (2*n) p e) (ht : Turn t)
    (div : (p.nat:ℤˢ) ∣ k) (fade : drive * (t:ℝˢ) + k ≺ span) :
    bite (R x (back _ t) • Y) (G (iconst _ k) • Y) ≺ 1 := by
  have pos := vn.1.pos
  have hk : (k:ℝˢ) ≼ₐ[pasFuel] shearBase := by trop only [fade,h.good,ht]
  have c := h.half x pos (by rw [len]) thin.le ht.size hk div fade
  have g := h.toll_bound vn.2 (Compression.smallAxis x)
  have a := F.asleep h.good h.narrow h.ns vn
    (by rw [← len]; push_cast; trop only) (Compression.smallAxis x)
  unfold back at *
  trop only [c,a,g.firm (by trop only [a]) (by trop only)]


lemma hit (x : Axis m) (len : m = volLong) (thin : Thin m p e) (ht : Turn t)
    (div : (p.nat:ℤˢ) ∣ k) (fade : drive * (t:ℝˢ) + k ≺ span) :
    bite (R x (back _ t) • Y) (G (iconst _ k) • Y) ≺ 1 := by
  have vm : Bank.viable m := len.symm ▸ ⟨twoSize_volLong,range_long⟩
  obtain ⟨n,eq,v⟩ := Bank.split vm (by rw [len]; trop only)
  subst eq; exact h.hit_bit x len v thin ht div fade



lemma twin_hit (x : Axis volLong) (thin : Thin volLong p e) (ht : Turn t)
    (div : (p.nat:ℤˢ) ∣ k) (fade : drive * (t:ℝˢ) + k ≺ span) :
    Mist 2 (R x (back _ t) • Y) (G (iconst _ k) • Y) := by
  have rt := ht.ready x vol_volLong
  have rk : LoadsRaw (iconst z.Spect k) := .const (by trop only [fade,h.good,ht])
  have c : Commute (R x (back _ t)) (G (iconst _ k)) :=
    h.skid.tuned.move_fire h.skid.tuned.self rt rk (.const _ _)
  have u := h.skid.add rt rt.neg
  rw [add_neg_cancel, (h.ear.trio F.torch).move_zero,one_smul,mul_smul] at u
  have v := h.blend rk rk.neg
  rw [add_neg_cancel, (h.ear.trio F.torch).gun_zero,one_smul] at v
  change Mist _ (R x (back _ t) • R x (-(back _ t)) • Y) Y at u
  have f := mist_bite
    ((u.mono (w:=2) (by trop only)).smul (G (iconst _ k))) (v.smul (R x (back _ t)))
  rw [show ∀ X : (z.main.vault s p e).Flag, R x (back _ t) • G (iconst _ k) • X =
      G (iconst _ k) • R x (back _ t) • X by intro; rw [← mul_smul,c.eq,mul_smul],
    bite_smul,bite_smul] at f

  rw [show -back z.Spect t = back _ (-t) by standardize; rfl,
      show -iconst z.Spect k = iconst _ (-k) by standardize; rfl] at f
  have g := h.hit x rfl thin (t:=-t)
    (by unfold Pas.Turn; push_cast; trop only [ht])
    (dvd_neg.mpr div)
    (by push_cast; rw [mul_neg,← neg_add]; trop only [fade])
  trop only [h.hit x rfl thin ht div fade,g,f,
    nd_bite (R x (back _ t) • Y) (G (iconst _ k) • Y)]

include h

lemma tick_match (x : Axis volLong) (thin : Thin volLong p e) (ht : Turn t)
    (div : (p.nat:ℤˢ) ∣ k) (fade : drive * (t:ℝˢ) + k ≺ span) :
    Mist 2 (emb (F.furl s x t • F.lamp s q))
      (emb (F.torch.gun s (iconst _ k) • F.lamp s q)) := by
  have rk : LoadsRaw (iconst z.Spect k) := .const (by trop only [fade,h.good,ht])
  rw [(F.caravan_furl vol_volLong x ht).engrave h.post.landing,
    (Caravan.gun F.torch rk).engrave h.post.landing]
  exact h.twin_hit x thin ht div fade
