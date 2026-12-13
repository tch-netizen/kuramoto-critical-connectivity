import SmallSchurCritical

noncomputable section
namespace KuramotoCore.Round12.SmallArc
open Current (Four)

def nextEntry (m : Rates) : Four :=
  ![m ⟨0,by decide⟩ ⟨1,by decide⟩,m ⟨1,by decide⟩ ⟨2,by decide⟩,
    m ⟨2,by decide⟩ ⟨3,by decide⟩,m ⟨3,by decide⟩ ⟨0,by decide⟩]

theorem next_eq (m : Rates) (i : Fin 4) : m i (i+1)=nextEntry m i := by
  fin_cases i <;> rfl

end KuramotoCore.Round12.SmallArc
end

#print axioms KuramotoCore.Round12.SmallArc.next_eq
